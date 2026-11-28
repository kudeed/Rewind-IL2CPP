using Rewind.Analysis.Hir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Frame owners remain whole objects. A real parameter can ask for the
    // address of a field at offset zero, but only its exact original type and
    // full known layout establish that view. Incompatible types stay visible
    // to the existing call diagnostics/lifetime recovery.
    private HExpr FrameArgumentLocation(HExpr location, TypeSig held, TypeSig? expected) =>
        expected != null && FrameOwnerContains(held, expected)
            ? AtStart(location, held, expected)
            : location;
}
