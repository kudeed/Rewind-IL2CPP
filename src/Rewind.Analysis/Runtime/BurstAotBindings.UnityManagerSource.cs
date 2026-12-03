using System.Buffers.Binary;
using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    // These are identities derived from complete original constructors and call edges, never
    // addresses inferred from a type name, a neighbouring symbol, or a vtable-looking value.
    private sealed class UnityManagerSource
    {
        internal ulong Singleton, ArenaCursor, ArenaStart, Lazy, Create, Initialize, Shutdown;
        internal ulong Allocate, Reallocate, Release, AllocateCore, ReallocateCore, ReleaseCore;
        internal ulong GetAllocator, FallbackLabel, FindOwner, TryRelease, Registration, Unregistration;
        internal ulong BaseConstructor, BaseDestructor, HeapConstructor, BackendConstructor;
        internal ulong Backend, Heap, Tls, Guard, Debug, Dual, Bucket, Job;
        internal ulong TlsCreator, TlsInitializer, PointerSlot, InitialRelocation, Bookkeeping;
        internal ulong DualConstructor, BucketConstructor, JobConstructor, WarningLog;
        internal readonly Dictionary<ulong, (ulong Address, bool Write)> ScalarAccesses = [];
        internal readonly Dictionary<ulong, bool> OwnerChecks = [];
        internal readonly Dictionary<ulong, A64Instruction[]> Owners = [];
        internal readonly Dictionary<(ulong Target, byte Register, ulong Offset), bool> Consumers = [];
        internal readonly Dictionary<ulong, ulong> PointerCells = [];
    }

    private static bool UnityManagerAllocatorGraph(ElfImage image, ulong allocate, ulong reallocate,
        ulong release, int maximumBytes, int alignment, out UnityManagerSource? source)
    {
        source = null;
        if (maximumBytes is < 1 or > 65536 || alignment != 16 ||
            Body(image, allocate, UnityManagerAllocateEntry) is not { } alloc ||
            Body(image, reallocate, UnityManagerReallocateEntry) is not { } realloc ||
            Body(image, release, UnityManagerReleaseEntry) is not { } free ||
            !UnitySlot(alloc[4], alloc[7], 8, out ulong singleton) ||
            !UnitySlot(realloc[5], realloc[8], 8, out ulong resizeSingleton) ||
            !UnitySlot(free[3], free[6], 8, out ulong freeSingleton) ||
            singleton != resizeSingleton || singleton != freeSingleton ||
            alloc[25].Target != realloc[29].Target || alloc[25].Target != free[19].Target ||
            Body(image, alloc[25].Target, UnityManagerLazy) is not { } lazy ||
            lazy[11].Op != A64Op.Adr ||
            Body(image, lazy[11].Target, UnityManagerCreateThunk) is not { } createThunk ||
            Body(image, createThunk[0].Target, UnityManagerCreate) is not { } create ||
            !UnitySlot(create[4], create[7], 8, out ulong published) || published != singleton ||
            Body(image, create[59].Target, UnityManagerConstructor) is not { } ctor ||
            Body(image, create[69].Target, UnityManagerPostInitialize) is not { } post ||
            Body(image, ctor[11].Target, UnityAllocatorRegionConstructor) is not { } backendCtor ||
            !UnityLinearVtable(image, backendCtor[9], backendCtor[10], out ulong backend) ||
            !UnityRegionTracker(image, backend, [backend]) ||
            !UnityManagerInitialIndices(image, backendCtor[26], backendCtor[30]) ||
            !UnityManagerInitialIndices(image, ctor[33], ctor[36]) ||
            !UnityImportedFunction(image, ctor[16].Target, "memset") ||
            ctor[20].Target != ctor[16].Target || backendCtor[23].Target != ctor[16].Target ||
            !UnitySlot(create[53], create[55], 8, out ulong cursor) ||
            !UnitySlot(post[3], post[7], 8, out ulong postCursor) || cursor != postCursor ||
            !image.TryInitialRelativePointer(cursor, out ulong arenaStart, out ulong initialRelocation) || arenaStart == 0 ||
            image.U64(cursor) != arenaStart ||
            image.SectionAt(image.U64(cursor)) is not { IsWritable: true } arena ||
            image.U64(cursor) > ulong.MaxValue - 57984 || image.U64(cursor) + 57984 > arena.End)
            return false;

        // The one complete normal initializer is identified by its body; its call graph supplies
        // the actual configuration branches. Both debug and dual alternatives are proved.
        A64Instruction[]? initialize = UnityUniqueAllocatorBody(image, UnityManagerInitialize);
        if (initialize == null || !UnitySlot(initialize[2], initialize[3], 8, out ulong initialized) ||
            initialized != singleton || new[] {43,46,49}.Any(i => initialize[i].Target != alloc[25].Target) ||
            Body(image, initialize[10].Target, UnityManagerThreadSetup) is not { } thread ||
            Body(image, initialize[19].Target, UnityManagerPopulate) is not { } populate ||
            Body(image, thread[10].Target, UnityManagerGuardSetup) is not { } guardSetup ||
            Body(image, thread[22].Target, UnityAllocatorThreadConstructor) is not { } tlsCtor ||
            Body(image, guardSetup[11].Target, UnityAllocatorGuardConstructor) is not { } guardCtor ||
            Body(image, populate[28].Target, UnityAllocatorDebugConstructor) is not { } debugCtor ||
            Body(image, post[25].Target, UnityAllocatorHeapConstructor) is not { } heapCtor ||
            Body(image, populate[107].Target, UnityDualConstructor) is not { } dualCtor ||
            Body(image, populate[56].Target, UnityAllocatorBucketFactory) is not { } bucketFactory ||
            Body(image, bucketFactory[36].Target, UnityBucketConstructor) is not { } bucketCtor ||
            Body(image, populate[162].Target, UnityJobConstructor) is not { } jobCtor ||
            !UnityLinearVtable(image, tlsCtor[7], tlsCtor[8], out ulong tls) ||
            !UnityLinearVtable(image, guardCtor[6], guardCtor[7], out ulong guard) ||
            !UnityLinearVtable(image, debugCtor[4], debugCtor[5], out ulong debug) ||
            !UnityLinearVtable(image, heapCtor[13], heapCtor[14], out ulong heap) ||
            !UnityLinearVtable(image, dualCtor[11], dualCtor[12], out ulong dual) ||
            !UnityLinearVtable(image, bucketCtor[15], bucketCtor[16], out ulong bucket) ||
            !UnityLinearVtable(image, jobCtor[35], jobCtor[36], out ulong job) ||
            !UnityLinearVirtual(image, tls, 184, out ulong tlsCreator) ||
            !UnityLinearVirtual(image, job, 32, out ulong jobFreeEntry) ||
            Body(image, jobFreeEntry, UnityJobFree) is not { } jobFree) return false;

        // Every selected object's base constructor registers that same object in this manager.
        // The original constructor stores the returned ushort id at +72. Registration and
        // destruction are the inverse locked free-list operations, not an assumed counter.
        ulong baseConstructor = heapCtor[11].Target;
        if (tlsCtor[6].Target != baseConstructor || guardCtor[5].Target != baseConstructor ||
            debugCtor[2].Target != baseConstructor || dualCtor[8].Target != baseConstructor ||
            bucketCtor[10].Target != baseConstructor || jobCtor[16].Target != baseConstructor ||
            !UnityAllocatorBaseConstructor(image, baseConstructor, out ulong baseSingleton,
                out ulong baseLazy, out ulong registration) || baseSingleton != singleton ||
            baseLazy != alloc[25].Target ||
            !UnityAllocatorRegistration(image, registration, out int head, out int owners, out int capacity) ||
            head != 41304 || owners != 41312 || capacity != 2048 ||
            Body(image, baseConstructor, UnityJobBaseConstructor) is not { } baseCtor ||
            !UnityLinearVtable(image, baseCtor[3], baseCtor[4], out ulong baseTable) ||
            !UnityLinearVirtual(image, baseTable, 0, out ulong destructor) ||
            Body(image, destructor, UnityManagerBaseDestructor) is not { } baseDtor ||
            !UnitySlot(baseDtor[2], baseDtor[6], 8, out ulong pointerSlot) ||
            !image.TryReadOnlyRelativePointer(pointerSlot, out ulong referenced, out ulong relocation) ||
            referenced != singleton || baseDtor[15].Target != baseLazy ||
            !UnityAllocatorUnregistration(image, baseDtor[14].Target,
                out int returnHead, out int returnOwners, out int returnCapacity) ||
            returnHead != head || returnOwners != owners || returnCapacity != capacity)
            return false;

        if (!UnitySlot(thread[13], thread[17], 8, out ulong threadCursor) || threadCursor != cursor ||
            !UnitySlot(guardSetup[2], guardSetup[6], 8, out ulong guardCursor) || guardCursor != cursor ||
            !UnitySlot(populate[20], populate[22], 8, out ulong normalCursor) || normalCursor != cursor ||
            !UnitySlot(bucketFactory[4], bucketFactory[7], 8, out ulong bucketCursor) || bucketCursor != cursor ||
            !UnityManagerSameLinks(populate, heapCtor[0].Address, 74,93,357,376,435,452,496,515) ||
            !UnityManagerSameLinks(populate, dualCtor[0].Address, 392,466,529) ||
            populate[330].Target != debugCtor[0].Address ||
            !UnityManagerSameLinks(populate, jobCtor[0].Address, 179,195,276) ||
            !UnityDynamicHeapInitialization(image, heapCtor[54].Target, singleton, out ulong heapLazy) ||
            heapLazy != baseLazy || !UnityGuardPageAllocator(image, guard) ||
            !UnityDebugAllocator(image, debug, maximumBytes, alignment) ||
            !UnityDynamicHeapAllocator(image, heap, [backend], maximumBytes, 131072) ||
            !UnityDualAllocator(image, dual, dualCtor[0].Address, heap, bucket,
                bucketCtor[0].Address, backend, maximumBytes, alignment, 131072))
            return false;

        A64Instruction[]? core = Body(image, alloc[24].Target, UnityManagerAllocateCore);
        A64Instruction[]? resizeCore = Body(image, realloc[28].Target, UnityManagerReallocateCore);
        A64Instruction[]? get = core == null ? null : Body(image, core[33].Target, UnityManagerGetAllocator);
        A64Instruction[]? fallbackLabel = core == null ? null
            : Body(image, core[42].Target, UnityManagerFallbackLabel);
        A64Instruction[]? bookkeeping = UnityUniqueAllocatorBody(image, UnityManagerBookkeepingEntry);
        if (core == null || resizeCore == null || get == null || fallbackLabel == null ||
            bookkeeping == null || bookkeeping[6].Target != allocate ||
            core[58].Target != get[0].Address || core[71].Target != fallbackLabel[0].Address ||
            resizeCore[36].Target != core[0].Address || resizeCore[42].Target != free[18].Target ||
            resizeCore[58].Target != get[0].Address || resizeCore[85].Target != get[0].Address ||
            !UnityAllocatorScopedSynchronization(image, get[13].Target, get[20].Target) ||
            !UnityAllocatorThreadSelection(image, fallbackLabel[10].Target) ||
            !UnityManagerReallocateFallback(image, resizeCore[106].Target, out var fallback) || fallback == null ||
            fallback.AllocateCore != core[0].Address || fallback.GetAllocator != get[0].Address ||
            fallback.Release != free[18].Target || fallback.SelectFallbackLabel != fallbackLabel[0].Address ||
            !UnityLinearVirtual(image, tls, 48, out ulong tlsContains) ||
            !UnityLinearVirtual(image, tls, 40, out ulong tlsTryFree) ||
            fallback.TlsContains != tlsContains || fallback.TlsTryRelease != tlsTryFree ||
            !UnityLinearAllocatorPair(image, core[53].Target, resizeCore[81].Target, tlsCreator,
                backend, maximumBytes, alignment, out ulong key) ||
            !UnityLinearAllocatorDispatch(image, tls, tlsCreator, backend, maximumBytes, alignment, out ulong dispatchKey) ||
            key != dispatchKey ||
            !UnityJobTempAllocator(image, job, jobCtor[0].Address, backend, [backend],
                maximumBytes, alignment, (entry, label, bytes, align) =>
                    entry == bookkeeping[0].Address && label == 8 && bytes == 24 && align == 16,
                (warningAllocate, warningResize, warningRelease, warningLog, warningBytes, warningAlignment) =>
                    warningAllocate == allocate && warningResize == reallocate && warningRelease == release &&
                    warningLog == jobFree[51].Target && warningBytes == 10240 && warningBytes <= maximumBytes && warningAlignment == 16))
            return false;

        var result = new UnityManagerSource
        {
            Singleton = singleton, ArenaCursor = cursor, ArenaStart = image.U64(cursor),
            Lazy = baseLazy, Create = create[0].Address, Initialize = initialize[0].Address,
            Allocate = allocate, Reallocate = reallocate, Release = release,
            AllocateCore = core[0].Address, ReallocateCore = resizeCore[0].Address,
            ReleaseCore = fallback.Release, GetAllocator = get[0].Address,
            FallbackLabel = fallbackLabel[0].Address, FindOwner = fallback.FindOwner,
            TryRelease = fallback.TryRelease, Registration = registration,
            Unregistration = baseDtor[14].Target, BaseConstructor = baseConstructor,
            BaseDestructor = destructor, HeapConstructor = heapCtor[0].Address,
            BackendConstructor = backendCtor[0].Address, Backend = backend, Heap = heap,
            Tls = tls, Guard = guard, Debug = debug, Dual = dual, Bucket = bucket, Job = job,
            TlsCreator = tlsCreator, PointerSlot = pointerSlot, InitialRelocation = initialRelocation,
            WarningLog = jobFree[51].Target, Bookkeeping = bookkeeping[0].Address, DualConstructor = dualCtor[0].Address,
            BucketConstructor = bucketCtor[0].Address, JobConstructor = jobCtor[0].Address,
        };
        result.PointerCells.Add(pointerSlot, singleton);
        result.PointerCells.Add(relocation, pointerSlot);
        result.PointerCells.Add(relocation + 16, singleton);
        result.PointerCells.Add(initialRelocation, cursor);
        result.PointerCells.Add(initialRelocation + 16, arenaStart);
        foreach (var body in new[] {alloc,realloc,free,lazy,createThunk,create,ctor,post,backendCtor,
            initialize,thread,guardSetup,tlsCtor,guardCtor,debugCtor,heapCtor,dualCtor,bucketFactory,
            bucketCtor,jobCtor,baseCtor,baseDtor,core,resizeCore,get,fallbackLabel,bookkeeping})
            result.Owners.Add(body[0].Address, body);
        // Complete bodies above establish the following phase-dependent source set:
        //   pre-initialization: the published bootstrap, with null bucket and the embedded backend;
        //   disabled allocation: the first registered GuardPage object;
        //   label1: that same TLS object (or its normal null/fallback result);
        //   label1 fallbacks: label5 / label7 JobTemp, then label159's debug-or-dual default.
        // Label8 bookkeeping uses the same default and the same bootstrap before normal init.
        //
        // The original populate loop replaces only pointers equal to the bootstrap. It never
        // replaces the already installed label1 TLS object. Job objects change only their actual
        // label records; both warning flags are retained. Labels >=173/custom allocators are not
        // added to this source set. Valid owned allocations, not corrupted/freed native objects,
        // are the domain of the component prefix contracts.
        if (!UnityManagerBindSourceOperations(image, result)) return false;
        source = result;
        return true;
    }

    private static bool UnityManagerSameLinks(A64Instruction[] body, ulong target, params int[] indices) =>
        indices.All(index => body[index].Target == target);

    private static A64Instruction[]? UnityUniqueAllocatorBody(ElfImage image, Pattern pattern)
    {
        A64Instruction[]? result = null;
        foreach (FunctionRange range in image.FunctionTable)
        {
            if (range.Chained || range.End - range.Start != (ulong)pattern.Words.Length * 4 ||
                !image.IsMapped(range.Start, 4) || image.U32(range.Start) != pattern.Words[0]) continue;
            if (Body(image, range.Start, pattern) is not { } body) continue;
            if (result != null) return null;
            result = body;
        }
        return result;
    }

    private static bool UnityManagerInitialIndices(ElfImage image, A64Instruction page, A64Instruction load)
    {
        if (page.Op != A64Op.Adrp || load.Op != A64Op.Ldr || !load.Vector || load.Size != 16 ||
            load.Mode != A64Mode.Offset || load.Rn != page.Rd || load.Imm < 0) return false;
        ulong at = checked(page.Target + (ulong)load.Imm);
        return image.TrySpan(at, 16, out var values) &&
            (image.SectionAt(at) is { IsWritable: false } || image.IsReadOnlyAfterLoad(at)) &&
            (image.SectionAt(at + 15) is { IsWritable: false } || image.IsReadOnlyAfterLoad(at + 15)) &&
            BinaryPrimitives.ReadUInt64LittleEndian(values) == 0 &&
            BinaryPrimitives.ReadUInt64LittleEndian(values[8..]) == 1;
        // The complete constructor writes (1,2),(3,4),... then reserves id0 and sets head=1.
        // Register pops that locked list and the matching destructor pushes its still-valid id.
        // Exhaustion/corrupt ids are not turned into a successful allocation by a logging branch.
    }
}
