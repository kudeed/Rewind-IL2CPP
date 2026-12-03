using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Runtime;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A single original eight-byte load can choose between two complete
    // adjacent scalar pairs. Keep the two lanes; neither is an address value
    // or unknown padding. Materialize's existing SPair load case captures
    // both selected values at the original load before any later mutation.
    private Sem? SelectedNumericWordLoad(Node load)
    {
        if (load.Op != Op.Load || load.Type != VT.I64 || load.In.Length != 1) return null;
        AddressParts address = Decompose(load.In[0]);
        if (address.Base == null || address.Index == null || address.Scale <= 0 ||
            TwoWay(address.Index) is not { } choice) return null;
        long yesOffset, noOffset;
        try
        {
            yesOffset = checked(address.Offset + checked(address.Scale * choice.WhenTrue));
            noOffset = checked(address.Offset + checked(address.Scale * choice.WhenFalse));
        }
        catch (OverflowException) { return null; }
        if (ResolveParts(address with { Offset = yesOffset, Index = null, Scale = 0 }, 8) is not PPair yes ||
            ResolveParts(address with { Offset = noOffset, Index = null, Scale = 0 }, 8) is not PPair no ||
            !ExactScalarLane(yes.Low, no.Low) || !ExactScalarLane(yes.High, no.High)) return null;
        HExpr condition = Condition(choice.Condition);
        if (!IsPure(condition)) return null;
        return new SPair(new HSelect(condition, yes.Low, no.Low) { Type = yes.Low.Type },
            new HSelect(condition, yes.High, no.High) { Type = yes.High.Type });
    }

    private bool ExactScalarLane(HExpr yes, HExpr no)
    {
        if (yes.Type is not { } type || no.Type?.Key != type.Key || Open(type) ||
            _p.Layouts.SizeOf(type) is not { Known: true, Size: 4 } || !IsPure(yes) || !IsPure(no)) return false;
        TypeSig numeric = type;
        if (type.Definition is { IsEnum: true } definition)
            numeric = definition.EnumUnderlyingType ?? type;
        return numeric is PrimitiveSig { Element: Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.R4 };
    }
}
