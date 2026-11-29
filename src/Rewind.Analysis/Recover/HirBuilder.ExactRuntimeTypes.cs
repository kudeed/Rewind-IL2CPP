using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private (MethodDef ObjectType, MethodDef HandleType)? _exactTypeMethods;
    private bool _lookedForExactTypeMethods;

    private (MethodDef ObjectType, MethodDef HandleType)? ExactTypeMethods()
    {
        if (_lookedForExactTypeMethods) return _exactTypeMethods;
        _lookedForExactTypeMethods = true;
        TypeDef? obj = _m.FindType("System.Object"), type = _m.FindType("System.Type"),
            handle = _m.FindType("System.RuntimeTypeHandle");
        if (obj == null || type == null || handle == null ||
            !ReferenceEquals(type.Assembly, obj.Assembly) || !ReferenceEquals(handle.Assembly, obj.Assembly)) return null;
        MethodDef[] get = obj.Methods.Where(m => m.Name == "GetType" && !m.IsStatic && !m.IsVirtual &&
            m.GenericParameters.Length == 0 && m.Parameters.Length == 0 && ReferenceEquals(m.ReturnType, type.Sig)).ToArray();
        MethodDef[] from = type.Methods.Where(m => m.Name == "GetTypeFromHandle" && m.IsStatic &&
            m.GenericParameters.Length == 0 && m.Parameters.Length == 1 &&
            ReferenceEquals(m.Parameters[0].Type, handle.Sig) && ReferenceEquals(m.ReturnType, type.Sig)).ToArray();
        if (get.Length != 1 || from.Length != 1) return null;
        return _exactTypeMethods = (get[0], from[0]);
    }

    // Pointer equality of runtime classes is exact type equality. An isinst also accepts derived
    // classes, covariant arrays and nullable boxing, so it is not this native predicate.
    private HExpr? ExactRuntimeClassTest(Node klass, Node obj, TypeSig target, bool equal, Node at)
    {
        if (target.IsVoid || target is ByRefSig or PointerSig || Open(target) || !Nameable(target) ||
            Peek(obj) is not SVal value || !IsReference(value.Type) ||
            ExactTypeMethods() is not { } methods || !RuntimeClassReadOrder(klass, obj, at)) return null;
        var actual = new HCall { Method = methods.ObjectType, This = Value(obj), Type = methods.ObjectType.ReturnType };
        var token = new HTypeExpr(HTypeOp.TypeToken, target, null) { Type = methods.HandleType.Parameters[0].Type };
        var expected = new HCall { Method = methods.HandleType, Arguments = [token], Type = methods.HandleType.ReturnType };
        return new HCompare(equal ? HCompareOp.Eq : HCompareOp.Ne, actual, expected) { Type = _bool };
    }

    private Sem? ExactRuntimeClassSelect(Node klass, Node obj, TypeSig target, Node at)
    {
        if (ExactRuntimeClassTest(klass, obj, target, equal: true, at) is not { } condition) return null;
        // The native result is the original boxed/reference object or null. For a value type keep it
        // boxed; a later actual unbox supplies value semantics. Reference results may be narrowed only
        // on the exact-match arm, where this cast cannot introduce a new failure.
        TypeSig type = IsReference(target) ? target : _object;
        HExpr same = IsReference(target)
            ? new HTypeExpr(HTypeOp.CastClass, target, Value(obj)) { Type = target }
            : Value(obj);
        return new SVal(new HSelect(condition, same, new HConst(null, type)) { Type = type });
    }

    private bool RuntimeClassReadOrder(Node klass, Node obj, Node at)
    {
        var active = new HashSet<Node>();
        var proved = new HashSet<Node>();
        var reads = new HashSet<Node>();
        int budget = 96;
        bool Read(Node node, int depth)
        {
            if (proved.Contains(node)) return true;
            if (node.Dead || depth > 8 || budget-- <= 0 || !active.Add(node)) return false;
            try
            {
                if (node.Op == Op.Load && node.Type.Bytes() == _ptr && node.In.Length == 1 &&
                    OrdinaryMetadataPointerLoad(node) &&
                    MetadataAddress(node.In[0], out Node? basis, out long offset) && offset == 0 &&
                    ReferenceEquals(basis, obj))
                {
                    reads.Add(node);
                    if (reads.Count > 32) return false;
                    proved.Add(node);
                    return true;
                }
                if (node.Op != Op.Phi || node.Block == null || !node.Block.Phis.Contains(node) ||
                    node.In.Length != node.Block.Preds.Count || node.In.Length is < 2 or > 16) return false;
                bool grounded = false;
                foreach (Node input in node.In)
                {
                    if (ReferenceEquals(input, node)) continue;
                    if (!Read(input, depth + 1)) return false;
                    grounded = true;
                }
                if (grounded) proved.Add(node);
                return grounded;
            }
            finally { active.Remove(node); }
        }
        if (!Read(klass, 0) || reads.Count == 0) return false;
        foreach (Node read in reads)
        {
            // A dominating non-null edge already preserved the null observation. Otherwise the
            // GetType call must stay in this block before any potentially observable intervening work.
            if (ArrayObservedNonNull(obj, read)) continue;
            if (read.Block == null || !ReferenceEquals(read.Block, at.Block)) return false;
            int first = read.Block.Nodes.IndexOf(read), last = read.Block.Nodes.IndexOf(at);
            if (first < 0 || last <= first) return false;
            for (int i = first + 1; i < last; i++)
            {
                Node between = read.Block.Nodes[i];
                if (between.Dead) continue;
                if (between.Op is Op.Const or Op.Param or Op.SlotValue or Op.Add or Op.Sub or Op.Mul or
                    Op.And or Op.Or or Op.Xor or Op.Neg or Op.Not or Op.Shl or Op.ShrS or Op.ShrU or
                    Op.ZExt or Op.SExt or Op.Trunc or Op.Concat or Op.CmpEq or Op.CmpNe or
                    Op.CmpLtS or Op.CmpLeS or Op.CmpLtU or Op.CmpLeU) continue;
                // Exact immutable class descriptors are metadata, not an intervening business read.
                if (between.Op == Op.Load && OrdinaryMetadataPointerLoad(between) &&
                    _sem.TryGetValue(between, out Sem? meaning) && meaning is SKlass) continue;
                return false;
            }
        }
        return true;
    }
}
