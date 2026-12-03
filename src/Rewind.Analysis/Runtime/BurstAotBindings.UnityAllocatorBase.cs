using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    // These returned identities are obligations for the enclosing manager/object-domain proof.
    // An executable registration target alone does not establish ownership of an arbitrary object.
    private static bool UnityAllocatorBaseConstructor(ElfImage image, ulong entry,
        out ulong singletonSlot, out ulong managerGetter, out ulong registration)
    {
        singletonSlot = managerGetter = registration = 0;
        A64Instruction[]? body = Body(image, entry, UnityJobBaseConstructor);
        if (body == null || !UnityImportedFunction(image, body[9].Target, "strlen") ||
            !UnityImportedFunction(image, body[17].Target, "memcpy")) return false;
        A64Instruction page = body[18], add = body[19];
        if (page.Op != A64Op.Adrp || add.Op != A64Op.AddImm || !add.Is64 || add.SetFlags ||
            add.Rn != page.Rd || add.Rd != page.Rd || add.Imm < 0 ||
            page.Target > ulong.MaxValue - (ulong)add.Imm) return false;
        ulong slot = page.Target + (ulong)add.Imm;
        if ((slot & 7) != 0 || !image.TrySpan(slot, 8, out _) ||
            image.SectionAt(slot) is not { IsWritable: true, IsExecutable: false } section ||
            section.End - slot < 8 || image.IsReadOnlyAfterLoad(slot) ||
            image.IsReadOnlyAfterLoad(slot + 7) ||
            (body[28].Target & 3) != 0 || !image.IsCodeAddress(body[28].Target) ||
            (body[23].Target & 3) != 0 || !image.IsCodeAddress(body[23].Target)) return false;
        singletonSlot = slot;
        managerGetter = body[28].Target;
        registration = body[23].Target;
        return true;
        // The native bounded name copy writes at most 64 bytes at this+8 for supported name
        // lengths. Both paths reload the same singleton and register exactly this, then store
        // the returned low 16-bit owner id at +72. Lazy initialization and registration must
        // still be independently bound; their effects remain in the original constructor.
    }

    private static readonly Pattern UnityJobBaseConstructor = new(
        [0xa9be57feu,0xa9014ff4u,0xaa0003f3u,0xf0004bc8u,0x91220108u,0xaa0003f5u,0xaa0103e0u,0xaa0103f4u,0xf80086a8u,0x9425425au,0x528007e8u,0x7100fc1fu,0xaa1403e1u,0x1a88b008u,0xaa1503e0u,0x11000508u,0x93407d02u,0x94254256u,0x90005554u,0x91318294u,0xf9400280u,0xb40000e0u,0xaa1303e1u,0x97fff139u,0x79009260u,0xa9414ff4u,0xa8c257feu,0xd65f03c0u,0x97ffeea8u,0xf9400280u,0x17fffff8u],
        [9, 17, 23, 28], [3, 18], []);
}
