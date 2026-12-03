using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private (Node Object, TypeSig Type, bool WhenTrue)? AssignableClassTest(Node condition)
    {
        if (AssignableClassTestCall(condition) is not { } match ||
            match.Call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info ||
            _p.Helpers.KindAt(info.Target) != HelperKind.IsAssignableFrom ||
            IntAt(match.Call, 0) is not { } expected || IntAt(match.Call, 1) is not { } actual ||
            EvalKlass(expected) is not { } type || !IsReference(type) ||
            Eval(actual) is not SObjKlass klass) return null;
        return (klass.Object, type, match.WhenTrue);
    }

    internal static (Node Call, bool WhenTrue)? AssignableClassTestCall(Node condition)
    {
        if (condition.Op is not (Op.CmpEq or Op.CmpNe) || condition.In.Length != 2) return null;
        Node value = condition.In[0], zero = condition.In[1];
        if (value.IsConstValue(0)) (value, zero) = (zero, value);
        if (!zero.IsConstValue(0)) return null;
        if (value.Op == Op.And && value.In.Length == 2 && value.In[1].IsConstValue(1)) value = value.In[0];
        for (int i = 0; i < 4 && value.Op is Op.ZExt or Op.SExt or Op.Trunc && value.In.Length == 1; i++) value = value.In[0];
        if (value is not { Op: Op.Proj, Imm: CallResult.IntReturn, In.Length: 1 } ||
            value.In[0].Op != Op.Call) return null;
        return (value.In[0], condition.Op == Op.CmpNe);
    }

    // Only the runtime-created wrapper's immutable managed exception member.
    // Two ordinary memory loads are never made aliases by this rule.
    internal static bool SameTypeTestObject(Node first, Node second) => ReferenceEquals(first, second) ||
        first is { Op: Op.Load, Type: VT.I64, In.Length: 1 } &&
        second is { Op: Op.Load, Type: VT.I64, In.Length: 1 } &&
        ReferenceEquals(first.In[0], second.In[0]) &&
        first.In[0] is { Op: Op.Idiom, Imm: (long)IdiomKind.CaughtWrapper, Aux: int };
}
