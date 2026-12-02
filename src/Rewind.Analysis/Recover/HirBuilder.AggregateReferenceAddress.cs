using Rewind.Analysis.Ir;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// An AAPCS64 aggregate word may be exactly one managed reference. Reuse that exact
    /// typed expression both as an address root and as a value (including null tests).
    /// Captured loads/results keep their existing expression; no source is reevaluated here.
    /// This does not convert a reference to integer bits. Actual numeric consumers retain
    /// the existing reference-arithmetic guards. Partial/padded/mixed words are unchanged.
    /// </summary>
    private Sem AggregateReferenceAddressBase(Node node, Sem semantic)
    {
        if (_m.Image.Arch != CpuArch.Arm64 || _ptr != 8 || node.Dead || node.Type != VT.I64 ||
            semantic is not SParts { Size: 8, Parts: [{ Offset: 0, Size: 8 } part] } ||
            part.Value.Type is not { } type || type.ContainsGenericParameter || !IsReference(type))
            return semantic;
        return new SVal(part.Value);
    }
}
