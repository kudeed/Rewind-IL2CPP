using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private HExpr? ScalarArgumentFieldMask(Node node)
    {
        if (NoStructNumbers || Environment.GetEnvironmentVariable("REWIND_NO_SCALAR_ARGUMENT_FIELD_BITS") != null ||
            node is not { Dead: false, Op: Op.And, Type: VT.I64, In.Length: 2, Aux: null }) return null;
        Node source = node.In[0], mask = node.In[1];
        if (source.IsConst) (source, mask) = (mask, source);
        if (mask is not { Dead: false, Op: Op.Const, Type: VT.I64, In.Length: 0, Aux: null } ||
            mask.UImm is not (0x100000000UL or 0xFFFFFFFFUL) ||
            source is not { Dead: false, Op: Op.Param, Type: VT.I64, In.Length: 0, Aux: null } ||
            Eval(source) is not SVal { Expr: HArg argument } ||
            ScalarArgumentFieldBits.Capture(_m, _l, argument, _p.Layouts.Of) is not { } proof ||
            !ReferenceEquals(proof.Source, source) || proof.Mask(mask.UImm, TypeForBits(node.Type)) is not { } result) return null;
        _h.Notes.Add("reconstructed scalar field mask from aggregate argument: " + argument.Type!.DisplayName + " mask=0x" + mask.UImm.ToString("X"));
        return result;
    }

    private HExpr? ScalarArgumentFieldNumber(HExpr expression, TypeSig target)
    {
        if (Environment.GetEnvironmentVariable("REWIND_NO_SCALAR_ARGUMENT_FIELD_BITS") != null ||
            expression is not HArg argument || target is not PrimitiveSig { Element: Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 } ||
            ScalarArgumentFieldBits.Capture(_m, _l, argument, _p.Layouts.Of) is not { } proof ||
            !_sem.TryGetValue(proof.Source, out Sem? semantic) ||
            semantic is not SVal value || !ReferenceEquals(value.Expr, expression) || proof.LowNumber(target) is not { } result) return null;
        _h.Notes.Add("reconstructed exact Int32 field from aggregate argument: " + argument.Type!.DisplayName);
        return result;
    }
}
