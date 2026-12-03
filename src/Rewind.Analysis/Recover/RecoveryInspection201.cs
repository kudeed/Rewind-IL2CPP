using Rewind.Analysis.Hir;

namespace Rewind.Analysis.Recover;

// Opt-in, synchronous, read-only observation of the exact build already being
// performed. The batch owns thread-local filtering and serialization. No
// function, builder, translation or shared recovery cache is retained here.
public static class RecoveryInspection201
{
    [ThreadStatic]
    public static Action<LiftedMethod, HirBuilder, HMethod>? Observer;
}
