using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    // A self-dispatching TryFree is useful only with this same table's independently proved
    // Contains and Free contracts. It neither assumes ownership nor erases a failed lookup.
    internal static bool UnityAllocatorSelfTryFree(ElfImage image, ulong table) =>
        AllocatorSlot(image, table, 40, out ulong tryFree) &&
        AllocatorSlot(image, table, 64, out ulong searchable) &&
        AllocatorBody(image, tryFree, UnityOwnershipTryFreeBody) != null &&
        AllocatorBody(image, searchable, UnityOwnershipSearchableBody) != null;

    private static readonly AllocatorTemplate UnityOwnershipTryFreeBody = new(new(
        [
            0xA9BE57FEu, 0xA9014FF4u, 0xF9400008u, 0xAA0003F3u, 0xAA0103F4u, 0xF9401908u, 0xD63F0100u, 0x2A0003F5u,
            0x360000C0u, 0xF9400268u, 0xAA1303E0u, 0xAA1403E1u, 0xF9401108u, 0xD63F0100u, 0xA9414FF4u, 0x120002A0u,
            0xA8C257FEu, 0xD65F03C0u
        ], [], [], []), []);

    private static readonly AllocatorTemplate UnityOwnershipSearchableBody = new(new(
        [
            0x52800020u, 0xD65F03C0u
        ], [], [], []), []);
}
