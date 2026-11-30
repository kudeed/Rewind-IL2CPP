using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    // A shape query for the enclosing manager invariant. It does not establish that a live
    // allocator has been registered, nor that all registered objects can occupy a given label.
    private static bool UnityAllocatorRegistration(ElfImage image, ulong entry,
        out int ownerHeadOffset, out int ownerTableOffset, out int ownerCapacity)
    {
        ownerHeadOffset = ownerTableOffset = ownerCapacity = 0;
        A64Instruction[]? wrapper = Body(image, entry, UnityRegisterAllocatorEntry);
        A64Instruction[]? body = wrapper == null ? null : Body(image, wrapper[2].Target,
            UnityRegisterAllocatorCore);
        if (body == null ||
            !UnityAllocatorScopedSynchronization(image, body[12].Target, body[60].Target) ||
            !UnityImportedFunction(image, body[72].Target, "__stack_chk_fail")) return false;
        ownerHeadOffset = 8432 + 32872;
        ownerTableOffset = 8432 + 32880;
        ownerCapacity = 2048;
        return true;
        // Under the independently maintained in-range free-list invariant, one locked operation
        // takes the ushort head id, reads the next id from that table cell, writes exactly incoming
        // this into the cell, updates the head, and returns the original id. BaseConstructor stores
        // that same id at allocator+72. Manager lookup must bind this exact table and layout.
        // Exhaustion logs and still reaches the original table code: the warning is NOT an abort
        // and cannot prove the index is in range. The enclosing object-domain gate must establish
        // the valid owner/free-list state; this matcher cannot turn a corrupt/exhausted id into it.
    }

    private static readonly Pattern UnityRegisterAllocatorEntry = new(
        [0x52841e08u,0x8b080000u,0x17ffffb5u],
        [2], [], []);

    private static readonly Pattern UnityRegisterAllocatorCore = new(
        [0xd103c3ffu,0xf9005bfeu,0xa90c5ff8u,0xa90d57f6u,0xa90e4ff4u,0xd53bd056u,0xaa0003f5u,0xaa0103f4u,0xf94016c8u,0x910023e0u,0x910042a1u,0xf90057e8u,0x97e2afbcu,0x52900d17u,0x78776ab3u,0xf120027fu,0x540004c3u,0x90ffa240u,0x9107ac00u,0x910203e8u,0x52810001u,0x910203f8u,0x94003323u,0x52800029u,0xf94043eau,0xb0ffa108u,0x912dad08u,0x390163e9u,0x39427fe9u,0x910043e0u,0xa90223e8u,0x7101013fu,0xf90033ffu,0x9a8a3309u,0xd0ffa66au,0xb9006bffu,0x3dc26940u,0xa90723e8u,0xa90123e9u,0xf9001be8u,0x3c8383e0u,0xb9004bffu,0xf9002bffu,0x940c71f2u,0x39427fe8u,0x121a0508u,0x7101011fu,0x540000e1u,0xf94043e0u,0x794143e1u,0xb0ffa102u,0x912dac42u,0x52804303u,0x97fffbc2u,0x8b130ea8u,0x52900e09u,0x910023e0u,0xf869690au,0xf8296914u,0x78376aaau,0x97e2afcau,0xf94016c8u,0xf94057e9u,0xeb09011fu,0x54000101u,0x2a1303e0u,0xa94e4ff4u,0xa94d57f6u,0xf9405bfeu,0xa94c5ff8u,0x9103c3ffu,0xd65f03c0u,0x94255110u],
        [12, 22, 43, 53, 60, 72], [17, 25, 34, 50], []);
}
