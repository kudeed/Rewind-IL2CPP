using System.Runtime.CompilerServices;
using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    private readonly record struct UnityTlsKeyInputs(ulong Outer, ulong Creator, ulong Backend,
        int MaxBytes, int Alignment, ulong Allocate, ulong Reallocate, ulong Release);
    private sealed class UnityTlsKeyAnswers
    {
        internal readonly Dictionary<UnityTlsKeyInputs, (bool Proved, ulong Initializer, int ArrayBytes)> Values = [];
    }
    private static readonly ConditionalWeakTable<ElfImage, UnityTlsKeyAnswers> UnityTlsKeys = new();

    // The image is the frozen original dependency. This proves the key's entire address/use
    // domain, not just one successful pthread_setspecific call. The caller separately binds the
    // outer object and backend identities and the real MemoryManager entry points.
    private static bool UnityLinearAllocatorTlsDomain(ElfImage image, ulong outerTable, ulong creator,
        ulong backendTable, int maxAllocationBytes, int alignment,
        ulong managerAllocate, ulong managerReallocate, ulong managerRelease,
        Func<int, int, int, bool> registryBufferApproval, out ulong initializer)
    {
        initializer = 0;
        if (registryBufferApproval == null) return false;
        var key = new UnityTlsKeyInputs(outerTable, creator, backendTable, maxAllocationBytes,
            alignment, managerAllocate, managerReallocate, managerRelease);
        var answers = UnityTlsKeys.GetValue(image, _ => new()).Values;
        (bool Proved, ulong Initializer, int ArrayBytes) answer;
        lock (answers)
        {
            if (!answers.TryGetValue(key, out answer))
            {
                bool proved = UnityLinearAllocatorTlsDomainCore(image, key, out ulong init, out int bytes);
                answer = (proved, init, bytes);
                answers[key] = answer;
            }
        }
        // Cache only immutable native/key/node facts. The surrounding object-domain approval
        // is deliberately checked on every call, including cache hits, outside the cache lock.
        // Its labels, size and alignment are independent of the string allocation budget.
        if (!answer.Proved || !registryBufferApproval(1, answer.ArrayBytes, 8) ||
            !registryBufferApproval(16, answer.ArrayBytes, 8)) return false;
        initializer = answer.Initializer;
        return true;
    }

    private static bool UnityLinearAllocatorTlsDomainCore(ElfImage image, UnityTlsKeyInputs inputs,
        out ulong initializer, out int registryArrayBytes)
    {
        initializer = 0; registryArrayBytes = 0;
        if (!UnityLinearAllocatorDispatch(image, inputs.Outer, inputs.Creator, inputs.Backend,
                inputs.MaxBytes, inputs.Alignment, out ulong key) ||
            key > ulong.MaxValue - 65 ||
            !UnityLinearVirtual(image, inputs.Outer, 184, out ulong publishedCreator) ||
            publishedCreator != inputs.Creator) return false;

        // Every approved owner below first passes a complete native-body match, then its key,
        // import and callback roles are checked. The scalar-domain walker may not approve a
        // function merely because its address appeared in a previous input or a reader list.
        var approved = new Dictionary<ulong, int>();
        void Remember(A64Instruction[] body) => approved[body[0].Address] = checked(body.Length * 4);
        bool Approve(FunctionRange owner) => !owner.Chained &&
            approved.TryGetValue(owner.Start, out int bytes) &&
            owner.End == owner.Start + (uint)bytes;

        (int Slot, Pattern Shape, int Page, int Load, int Call, int Width)[] readers =
        [
            (16, UnityTlsAllocate, 2, 3, 8, 8),
            (24, UnityTlsReallocate, 2, 3, 9, 8),
            (32, UnityTlsFree, 7, 8, 13, 8),
            (40, UnityTlsTryFree, 1, 2, 6, 8),
            (48, UnityTlsContains, 1, 2, 6, 8),
            (56, UnityTlsSize, 1, 3, 6, 8),
            (64, UnityTlsHasCurrent, 0, 1, 5, 8),
            (144, UnityTlsKeyMaintenance, 2, 3, 9, 8),
            (192, UnityTlsKeyReplaceRegion, 0, 1, 10, 8),
            (152, UnityTlsKeyFlush, 1, 2, 6, 8),
            (200, UnityTlsKeyCurrent, 0, 1, 4, 8),
        ];
        ulong getSpecific = 0, replaceRegion = 0, maintenanceTarget = 0;
        foreach (var reader in readers)
        {
            if (!UnityLinearVirtual(image, inputs.Outer, reader.Slot, out ulong entry) ||
                Body(image, entry, reader.Shape) is not { } code ||
                !UnitySlot(code[reader.Page], code[reader.Load], reader.Width, out ulong cell) ||
                cell != key) return false;
            ulong get = code[reader.Call].Target;
            if (getSpecific == 0) getSpecific = get;
            else if (get != getSpecific) return false;
            if (reader.Slot == 144) maintenanceTarget = code[16].Target;
            if (reader.Slot == 192) replaceRegion = entry;
            Remember(code);
        }
        if (!UnityImportedFunction(image, getSpecific, "pthread_getspecific") ||
            maintenanceTarget != replaceRegion ||
            Body(image, inputs.Creator, UnityCreateLinearAllocator) is not { } create ||
            !UnitySlot(create[30], create[32], 4, out ulong creatorKey) || creatorKey != key ||
            !UnityImportedFunction(image, create[33].Target, "pthread_setspecific") ||
            !UnityLinearVirtual(image, inputs.Outer, 136, out ulong clearEntry) ||
            Body(image, clearEntry, UnityTlsKeyClearCurrent) is not { } clear ||
            !UnitySlot(clear[9], clear[10], 4, out ulong clearKey) || clearKey != key ||
            clear[12].Target != create[33].Target ||
            !UnityImportedFunction(image, clear[97].Target, "__stack_chk_fail")) return false;
        Remember(create); Remember(clear);
        // Create's x1 is the actual newly constructed LinearAllocator; Clear's x1 is exactly
        // zero. All remaining key-value consumers above pass it only to pthread_getspecific.
        // The full bodies retain their original maintenance, logging, locking and release work.

        ImageSection[] initializerSections = image.Sections.Where(s => s.Name == ".init_array").ToArray();
        if (initializerSections.Length != 1) return false;
        ImageSection initializers = initializerSections[0];
        if (initializers.Size == 0 || initializers.Size % 8 != 0 ||
            initializers.Size > 1024 * 1024 ||
            !UnityTlsKeyReadOnly(image, initializers.Va, initializers.Size)) return false;
        A64Instruction[]? initialize = null;
        for (ulong at = initializers.Va; at < initializers.End; at += 8)
        {
            ulong entry = image.U64(at);
            if (!image.IsCodeAddress(entry) ||
                Body(image, entry, UnityTlsKeyInitialize) is not { } candidate ||
                !UnityTlsKeyAddress(candidate[6], candidate[7], out ulong candidateKey) ||
                candidateKey != key) continue;
            if (initialize != null) return false;
            initialize = candidate;
        }
        if (initialize == null ||
            !UnitySlot(initialize[0], initialize[1], 1, out ulong guard) || guard != key + 64 ||
            initialize[8].Op != A64Op.Str || initialize[8].Rn != initialize[0].Rd ||
            initialize[8].Size != 1 || initialize[8].Imm != initialize[1].Imm ||
            initialize[14].Op != A64Op.Adr || initialize[22].Op != A64Op.Adr ||
            !UnityImportedFunction(image, initialize[27].Target, "__cxa_atexit") ||
            !image.TrySpan(key, 65, out var initialState)) return false;
        foreach (byte value in initialState) if (value != 0) return false;
        A64Instruction[]? reset = Body(image, initialize[14].Target, UnityTlsKeyReset);
        A64Instruction[]? dispose = Body(image, initialize[22].Target, UnityTlsKeyDispose);
        A64Instruction[]? makeKey = Body(image, initialize[10].Target, UnityTlsKeyCreate);
        A64Instruction[]? deleteKey = dispose == null ? null
            : Body(image, dispose[7].Target, UnityTlsKeyDelete);
        if (reset == null || dispose == null || makeKey == null || deleteKey == null ||
            reset[4].Target != initialize[10].Target || reset[3].Target != dispose[7].Target ||
            !UnityImportedFunction(image, makeKey[3].Target, "pthread_key_create") ||
            !UnityImportedFunction(image, deleteKey[0].Target, "pthread_key_delete")) return false;
        Remember(initialize); Remember(reset); Remember(dispose);

        // The real ELF initializer, not the outer allocator constructor, creates this key. It
        // registers node key+8 with context=&key, null before callback and this exact reset after
        // callback; __cxa_atexit receives the same context and this exact disposer. Reset deletes
        // and recreates the key. Dispose unlinks that node, deletes the key and stores -1.
        // pthread_key_create's error arm is preserved, including its diagnostic call. This
        // lifetime statement applies to successful SDK initialization and still-valid objects;
        // it neither marks that error path NoThrow nor manufactures a key on failure.
        if (Body(image, initialize[20].Target, UnityTlsKeyRegister) is not { } register ||
            Body(image, dispose[3].Target, UnityTlsKeyUnregister) is not { } unregister ||
            !UnitySlot(register[0], register[2], 8, out ulong head) ||
            !UnityTlsKeyAddress(unregister[1], unregister[2], out ulong unlinkHead) ||
            unlinkHead != head || head > ulong.MaxValue - 8 ||
            head < key + 65 && key < head + 8 ||
            !image.TrySpan(head, 8, out _) || image.U64(head) != 0) return false;
        Remember(register); Remember(unregister);

        A64Instruction[]? before = null, after = null;
        foreach (FunctionRange range in image.FunctionTable)
        {
            if (range.End - range.Start is not (312 or 308)) continue;
            Pattern shape = range.End - range.Start == 312
                ? UnityTlsKeyBeforeCallbacks : UnityTlsKeyAfterCallbacks;
            if (Body(image, range.Start, shape) is not { } code ||
                !UnitySlot(code[5], code[8], 8, out ulong observedHead) ||
                observedHead != head) continue;
            if (code.Length == 78)
            {
                if (before != null) return false;
                before = code;
            }
            else
            {
                if (after != null) return false;
                after = code;
            }
        }
        if (before == null || after == null ||
            !UnityTlsKeyRegistry(image, register[0].Address, unregister[0].Address,
                before, after, inputs.Allocate, inputs.Reallocate, inputs.Release, key + 8,
                out registryArrayBytes)) return false;
        Remember(before); Remember(after);

        // The registry stores only node links, callback pointers and the exact context. The
        // proven private pointer-array/sort graph only rearranges node pointers. Its dispatchers
        // continue to call every other node with that node's own context and original ordering;
        // they are not treated as a registry containing only this TLS node.
        // Unknown native address users, aliases, pointer exports and additional setters still
        // fail the shared scalar closure. Valid native object/ABI use is required; arbitrary
        // memory corruption or numeric forgery of a private key is not an alternate setter.
        if (!UnityPrivateScalarDomain(image, [(key, 65), (head, 8)], Approve)) return false;
        initializer = initialize[0].Address;
        return true;
    }

    private static bool UnityTlsKeyRegistry(ElfImage image, ulong register, ulong unregister,
        A64Instruction[] before, A64Instruction[] after,
        ulong allocate, ulong reallocate, ulong release, ulong ownNode, out int arrayBytes)
    {
        arrayBytes = 0;
        if (before[28].Target != after[28].Target ||
            before[50].Target != after[49].Target ||
            before[72].Target != after[71].Target ||
            !UnityTlsKeyEmptyArray(image, before[4], before[7]) ||
            !UnityTlsKeyEmptyArray(image, after[4], after[7]) ||
            before[36].Op != A64Op.Adr || before[42].Op != A64Op.Adr ||
            after[36].Op != A64Op.Adr || after[42].Op != A64Op.Adr ||
            before[36].Target != before[42].Target ||
            before[36].Target != after[36].Target ||
            before[36].Target != after[42].Target ||
            Body(image, before[36].Target, UnityTlsKeyCompareNodes) == null ||
            Body(image, before[28].Target, UnityTlsKeyGrowArray) is not { } grow ||
            Body(image, grow[3].Target, UnityTlsKeyReserveArray) is not { } reserve ||
            Body(image, before[72].Target, UnityTlsKeyDisposeArray) is not { } dispose ||
            reserve[16].Target != reallocate || reserve[27].Target != allocate ||
            dispose[10].Target != release ||
            !UnityImportedFunction(image, reserve[35].Target, "memcpy") ||
            !UnityTlsKeySortGraph(image, before[50].Target)) return false;

        // These arrays really use label 1 and label 16, alignment 8. The complete direct-caller
        // and parameter-origin graph yields distinct static 56-byte nodes, not a callsite count.
        // A valid intrusive registry cannot contain the same node twice simultaneously.
        // Initial capacity is zero (encoded 1); each grow chooses one or twice the capacity.
        if (!UnityTlsRegistryNodeSources(image, register, unregister, out var nodes) ||
            !nodes.Contains(ownNode) || nodes.Count == 0 || nodes.Count > (1 << 26)) return false;
        long capacity = 1;
        while (capacity < nodes.Count) capacity <<= 1;
        // The dispatch loops narrow count to uint32. This static set bound also prevents count
        // and byte-size shifts from wrapping; manager approval is separately required outside
        // the cached key/source proof for both labels and this actual maximum byte extent.
        if (capacity * 8 > int.MaxValue) return false;
        arrayBytes = (int)(capacity * 8);
        return true;
    }

    private static bool UnityTlsKeySortGraph(ElfImage image, ulong entry)
    {
        if (Body(image, entry, UnityTlsKeySort) is not { } sort) return false;
        ulong three = sort[46].Target, partition = sort[84].Target, partial = sort[90].Target;
        ulong equal = sort[111].Target, five = sort[145].Target, four = sort[168].Target;
        ulong insertion = sort[180].Target, heap = sort[194].Target, unguarded = sort[210].Target;
        foreach (int i in new[] { 53, 59, 64, 75, 131 }) if (sort[i].Target != three) return false;
        if (sort[96].Target != partial || sort[105].Target != entry ||
            Body(image, three, UnityTlsKeySortThree) == null ||
            Body(image, partition, UnityTlsKeyPartitionRight) == null ||
            Body(image, equal, UnityTlsKeyPartitionEqual) == null ||
            Body(image, insertion, UnityTlsKeyInsertion) == null ||
            Body(image, unguarded, UnityTlsKeyUnguardedInsertion) == null ||
            Body(image, partial, UnityTlsKeyPartialInsertion) is not { } partly ||
            Body(image, four, UnityTlsKeySortFour) is not { } sortFour ||
            Body(image, five, UnityTlsKeySortFive) is not { } sortFive ||
            Body(image, heap, UnityTlsKeyHeapSort) is not { } heapSort ||
            sortFour[9].Target != three || sortFive[11].Target != four ||
            partly[37].Target != five || partly[43].Target != three ||
            partly[50].Target != three || partly[94].Target != four ||
            heapSort[21].Target != heapSort[42].Target ||
            Body(image, heapSort[21].Target, UnityTlsKeySiftDown) == null ||
            Body(image, heapSort[54].Target, UnityTlsKeyPopHeap) == null ||
            Body(image, heapSort[65].Target, UnityTlsKeySiftUp) == null) return false;
        // These complete bodies write only their own stack and eight-byte elements within the
        // input pointer array. Every indirect call receives the same comparator passed by the
        // dispatcher; the independently matched comparator only reads each node's priority.
        return true;
    }

    private static bool UnityTlsKeyAddress(A64Instruction page, A64Instruction add, out ulong address)
    {
        address = 0;
        if (page.Op != A64Op.Adrp || add.Op != A64Op.AddImm || !add.Is64 || add.SetFlags ||
            add.Rn != page.Rd || add.Rd != page.Rd || add.Imm < 0 ||
            page.Target > ulong.MaxValue - (ulong)add.Imm) return false;
        address = page.Target + (ulong)add.Imm;
        return true;
    }

    private static bool UnityTlsKeyEmptyArray(ElfImage image, A64Instruction page, A64Instruction load)
    {
        if (page.Op != A64Op.Adrp || load.Op != A64Op.Ldr || !load.Vector ||
            load.Mode != A64Mode.Offset || load.Size != 16 || load.Rn != page.Rd || load.Imm < 0 ||
            page.Target > ulong.MaxValue - (ulong)load.Imm - 16) return false;
        ulong literal = page.Target + (ulong)load.Imm;
        return UnityTlsKeyReadOnly(image, literal, 16) &&
            image.U64(literal) == 0 && image.U64(literal + 8) == 1;
    }

    private static bool UnityTlsKeyReadOnly(ElfImage image, ulong at, ulong bytes) =>
        bytes != 0 && at <= ulong.MaxValue - bytes && bytes <= int.MaxValue &&
        image.TrySpan(at, (int)bytes, out _) &&
        (image.SectionAt(at) is { IsWritable: false } || image.IsReadOnlyAfterLoad(at)) &&
        (image.SectionAt(at + bytes - 1) is { IsWritable: false } ||
            image.IsReadOnlyAfterLoad(at + bytes - 1));
}
