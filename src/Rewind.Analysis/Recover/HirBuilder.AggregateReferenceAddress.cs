using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// An AAPCS64 aggregate word may be exactly one managed reference or native pointer. Reuse that exact
    /// typed expression both as an address root and as a value (including null tests).
    /// Captured loads/results keep their existing expression; no source is reevaluated here.
    /// A void pointer remains a void pointer: its load width determines raw scalar bits, never a guessed\n    /// array element type or a new managed bounds check. This does not convert a reference to integer bits. Actual numeric consumers retain
    /// the existing reference-arithmetic guards. Partial/padded/mixed words are unchanged.
    /// </summary>
    private Sem AggregateReferenceAddressBase(Node node, Sem semantic)
    {
        if (_m == null || _m.Image.Arch != CpuArch.Arm64 || _ptr != 8 || node.Dead || node.Type != VT.I64 ||
            semantic is not SParts { Size: 8, Parts: [{ Offset: 0, Size: 8 } part] } ||
            part.Value.Type is not { } type || type.ContainsGenericParameter || !(IsReference(type) || type is PointerSig))
            return semantic;
        return new SVal(part.Value);
    }
}
