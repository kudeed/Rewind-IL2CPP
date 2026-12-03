using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Exact inline UnBox(obj, expectedClass) contract from libil2cpp codegen:
    // nonnull check, element_class equality, Unbox_internal / InvalidCast.
    // This is not a general element-class-to-object-type equivalence.
    private (Node Object, TypeSig Type)? CheckedUnboxElementComparison(Node comparison)
    {
        if (_cfg == null || comparison.Block is not { } block ||
            comparison.Op is not (Op.CmpEq or Op.CmpNe) ||
            block.Terminator is not { Op: Op.Branch } branch ||
            !ReferenceEquals(branch.In[0], comparison) || block.Succs.Count != 2) return null;

        Sem? ElementOwner(Node load)
        {
            if (load.Op != Op.Load || load.Type.Bytes() != _ptr || load.In.Length != 1) return null;
            AddressParts address = Decompose(load.In[0]);
            return address.Index == null && address.Offset == _p.Klass.ElementClass
                ? address.BaseSem : null;
        }
        Sem? left = ElementOwner(comparison.In[0]), right = ElementOwner(comparison.In[1]);
        Node obj; TypeSig expected;
        if (left is SObjKlass a && right is SKlass b) { obj = a.Object; expected = b.Type; }
        else if (right is SObjKlass c && left is SKlass d) { obj = c.Object; expected = d.Type; }
        else return null;
        if (!expected.IsValueType || expected.IsVoid || expected.Definition?.IsEnum == true || Open(expected) ||
            expected is ByRefSig or PointerSig or SzArraySig or ArraySig) return null;

        Block same = block.Succs[comparison.Op == Op.CmpEq ? 0 : 1];
        Block different = block.Succs[comparison.Op == Op.CmpEq ? 1 : 0];
        if (ReferenceEquals(same, different) || same.Preds.Count != 1 ||
            different.Preds.Count != 1 || different.Phis.Any(n => !n.Dead)) return null;
        Node[] failure = different.Nodes.Where(n => !n.Dead).ToArray();
        if (failure.Length != 2 || failure[0].Op != Op.Call || failure[1].Op != Op.Unreachable ||
            failure[0].Aux is not CallInfo { Indirect: false } invalid ||
            _p.Helpers.KindAt(invalid.Target) != HelperKind.ThrowInvalidCast ||
            !ReferenceEquals(IntAt(failure[0], 0), obj) ||
            IntAt(failure[0], 1) is not { } expectedNode ||
            EvalKlass(expectedNode) is not { } checkedType || checkedType.Key != expected.Key) return null;
        Node? unbox = same.Nodes.FirstOrDefault(n => !n.Dead && n.Op == Op.Call);
        if (unbox == null || unbox.Aux is not CallInfo { Indirect: false } info ||
            _p.Helpers.KindAt(info.Target) != HelperKind.Unbox ||
            !ReferenceEquals(IntAt(unbox, 0), obj) ||
            same.Nodes.TakeWhile(n => !ReferenceEquals(n, unbox)).Any(n => !n.Dead && n.IsEffect)) return null;

        // Preserve the original null failure path: isinst alone would turn a
        // null object's class load into an InvalidCast branch.
        bool nonnull = false;
        Block child = block;
        for (int depth = 0; depth < 64 && _cfg.ImmediateDominator(child) is { } parent &&
             !ReferenceEquals(parent, child); depth++, child = parent)
        {
            if (parent.Terminator is not { Op: Op.Branch } guard || parent.Succs.Count != 2) continue;
            Node test = guard.In[0];
            if (test.Op is not (Op.CmpEq or Op.CmpNe) || test.In.Length != 2) continue;
            if (!(ReferenceEquals(test.In[0], obj) && test.In[1].IsConstValue(0) ||
                  ReferenceEquals(test.In[1], obj) && test.In[0].IsConstValue(0))) continue;
            Block notNull = parent.Succs[test.Op == Op.CmpEq ? 1 : 0];
            if (notNull.Preds.Count == 1 && _cfg.Dominates(notNull, block)) { nonnull = true; break; }
        }
        return nonnull ? (obj, expected) : null;
    }
}
