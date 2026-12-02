using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    /// <summary>
    /// Bind a Unity object-slot write to the supplied primary image's actual API implementation.
    /// The callers use private stack cells: the complete implementation stores the original object
    /// once, then only marks a statically bounded GC bitmap. No object conversion or handle lookup
    /// is inferred from the API's name.
    /// </summary>
    internal static bool UnityManagedObjectSlot(ProgramAnalysis program, ElfImage unity, ulong slot)
    {
        if (program.FrozenUnityInput() is not { } supplied || !ReferenceEquals(supplied.Image, unity) ||
            program.Model.Image is not ElfImage primary || ReferenceEquals(primary, unity) ||
            !UnityBoundApi(unity, slot, "il2cpp_gc_wbarrier_set_field") ||
            !primary.Exports.TryGetValue("il2cpp_gc_wbarrier_set_field", out ulong entry) ||
            Body(primary, entry, ManagedObjectSlotApi) is not { } api ||
            Body(primary, api[2].Target, ManagedObjectSlotStore) is not { } store ||
            Body(primary, store[1].Target, ManagedObjectSlotBarrier) is not { } barrier ||
            Body(primary, barrier[13].Target, ManagedObjectSlotAtomic) is not { } atomic ||
            PageOffset(barrier[0], barrier[1]) is not { } enabled ||
            PageOffset(barrier[5], barrier[6]) is not { } bitmapBase ||
            PageOffset(atomic[1], atomic[2]) is not { } atomicMode) return false;

        // The original slot address only selects a bit and a 15-bit word index. The sole
        // subsequent write is an atomic OR within this global bitmap, on both LSE and LDXR
        // paths. The flag's value is irrelevant because both complete paths are covered.
        ulong firstWord = checked(bitmapBase + (70UL << 12) + 1248);
        return (enabled & 3) == 0 && (firstWord & 7) == 0 &&
            ManagedObjectGlobal(primary, enabled, 4) &&
            ManagedObjectGlobal(primary, atomicMode, 1) &&
            ManagedObjectGlobal(primary, firstWord, (1 << 15) * 8);
    }

    private static bool ManagedObjectGlobal(ElfImage image, ulong address, int bytes) =>
        bytes > 0 && image.IsMapped(address, bytes) &&
        image.SectionAt(address) is { IsExecutable: false, IsWritable: true } section &&
        (ulong)bytes <= section.End - address;

    private static readonly Pattern ManagedObjectSlotApi = new(
        [0xAA0103E0u, 0xAA0203E1u, 0x17FFF3D0u], [2], [], []);

    private static readonly Pattern ManagedObjectSlotStore = new(
        [0xF9000001u, 0x1402533Au], [1], [], []);

    private static readonly Pattern ManagedObjectSlotBarrier = new(
        [
            0xD0028C08u, 0xB9458908u, 0x340001A8u, 0xF81F0FFEu,
            0xD3528009u, 0x90027B8Au, 0x9102014Au, 0xD34CFC08u,
            0x5280002Bu, 0x8B090D49u, 0x9AC82160u, 0x91411928u,
            0x91138101u, 0x9401EB59u, 0xF84107FEu, 0xD65F03C0u,
        ], [13], [0, 5], [1, 6]);

    private static readonly Pattern ManagedObjectSlotAtomic = new(
        [
            0xD503245Fu, 0xD0028850u, 0x395E4210u, 0x34000070u,
            0xF8203020u, 0xD65F03C0u, 0xAA0003F0u, 0xC85F7C20u,
            0xAA100011u, 0xC80F7C31u, 0x35FFFFAFu, 0xD65F03C0u,
        ], [], [1], [2]);
}
