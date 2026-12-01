using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private bool CanElideStaticReloadBarrier(Node call, Node? address, bool managedVoid) =>
        StaticStoreBarrierProof.CanElide(_managedStoreBarrier, call, address, _cur, managedVoid, IsUsed,
            _p.Klass.StaticFields, slot => SlotSem(slot) is SKlass klass ? klass.Type : null, _p.Layouts.Statics) ||
        CanElideMetadataStaticStoreBarrier(call, address, managedVoid);
}
