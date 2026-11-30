using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    private static bool UnityManagerBindSourceOperations(ElfImage image, UnityManagerSource source)
    {
        bool Bind(A64Instruction[] body, ulong cell, params int[] indices)
        {
            foreach (int index in indices)
            {
                if (index < 0 || index >= body.Length) return false;
                A64Instruction op = body[index];
                if (op.Op is not (A64Op.Ldr or A64Op.Str) || op.Size != 8 || op.Vector ||
                    op.Signed || op.Mode != A64Mode.Offset ||
                    !source.ScalarAccesses.TryAdd(op.Address, (cell, op.Op == A64Op.Str))) return false;
            }
            return true;
        }
        A64Instruction[] At(ulong address) => source.Owners[address];
        var alloc = At(source.Allocate); var realloc = At(source.Reallocate); var release = At(source.Release);
        var create = At(source.Create); var initialize = At(source.Initialize);
        var post = At(create[69].Target); var thread = At(initialize[10].Target);
        var populate = At(initialize[19].Target); var guardSetup = At(thread[10].Target);
        var factory = At(populate[56].Target); var baseCtor = At(source.BaseConstructor);
        var baseDtor = At(source.BaseDestructor);
        if (!Bind(alloc, source.Singleton, 7,26) || !Bind(realloc, source.Singleton, 8,30) ||
            !Bind(release, source.Singleton, 6,20) || !Bind(create, source.Singleton, 7,60) ||
            !Bind(create, source.ArenaCursor, 55,58) || !Bind(post, source.ArenaCursor, 7,10,12,24) ||
            !Bind(initialize, source.Singleton, 3,11,20,44,47,50) ||
            !Bind(thread, source.ArenaCursor, 17,21) || !Bind(guardSetup, source.ArenaCursor, 6,10) ||
            !Bind(factory, source.ArenaCursor, 7,15) || !Bind(baseCtor, source.Singleton, 20,29) ||
            !Bind(baseDtor, source.Singleton, 8,16)) return false;
        // The complete Populate body dedicates callee-saved x29 to the same cursor page.
        // Exact opcodes/offsets and the page's binding were checked by the graph; this includes
        // both sides of every configuration branch, not one linear disassembly's reaching set.
        for (int i = 0; i < populate.Length; i++)
            if (populate[i].Rn == 29 && populate[i].Op is A64Op.Ldr or A64Op.Str &&
                populate[i].Mode == A64Mode.Offset && populate[i].Imm == (long)(source.ArenaCursor & 4095) &&
                !Bind(populate, source.ArenaCursor, i)) return false;

        if (AllocatorBody(image, At(source.HeapConstructor)[54].Target, UnityHeapInitialize) is not { } heapInit ||
            !Bind(heapInit, source.Singleton, 4)) return false;
        source.Owners[heapInit[0].Address] = heapInit;

        A64Instruction[]? shutdown = UnityUniqueAllocatorBody(image, UnityManagerShutdown);
        if (shutdown == null || !UnitySlot(shutdown[1], shutdown[2], 8, out ulong shutdownCell) ||
            shutdownCell != source.Singleton ||
            Body(image, shutdown[3].Target, UnityManagerShutdownCore) is not { } destroy ||
            Body(image, destroy[3].Target, UnityManagerDestroy) is not { } reset ||
            !UnityAllocatorThreadSelection(image, reset[16].Target) ||
            Body(image, destroy[33].Target, UnityManagerRegionDestructor) is not { } backendDtor ||
            !UnityLinearVtable(image, backendDtor[7], backendDtor[8], out ulong destructorTable) ||
            destructorTable != source.Backend ||
            !UnityImportedFunction(image, backendDtor[13].Target, "free") ||
            Body(image, backendDtor[16].Target, UnityAllocatorAtomicStats) == null ||
            !UnitySlot(destroy[26], destroy[31], 8, out ulong resetCursor) || resetCursor != source.ArenaCursor ||
            PageOffset(destroy[29], destroy[30]) != source.ArenaStart ||
            !Bind(shutdown, source.Singleton, 2,5) || !Bind(destroy, source.ArenaCursor, 31))
            return false;
        if (Body(image, post[11].Target, UnityManagerAuxiliaryCtor) is not { } auxiliary ||
            auxiliary[2].Target != source.BaseConstructor ||
            Body(image, At(source.BackendConstructor)[8].Target, UnityManagerRegionBaseCtor) is not { } regionBase ||
            Body(image, At(guardSetup[11].Target)[17].Target, UnityManagerSystemInfo) is not { } systemInfo ||
            regionBase[7].Target != systemInfo[0].Address ||
            !UnityImportedFunction(image, systemInfo[3].Target, "getpagesize")) return false;
        source.Owners[auxiliary[0].Address] = auxiliary;
        source.Owners[regionBase[0].Address] = regionBase;
        source.Owners[backendDtor[0].Address] = backendDtor;
        source.Shutdown = shutdown[0].Address;
        source.Owners[shutdown[0].Address] = shutdown;
        source.Owners[destroy[0].Address] = destroy;
        source.Owners[reset[0].Address] = reset;

        // Common output roles follow the complete original core bodies. No signature or name
        // is substituted for the physical input. Only actual manager r0 is permitted here.
        foreach (ulong target in new[] {source.AllocateCore, source.ReallocateCore, source.ReleaseCore,
            source.GetAllocator, source.FallbackLabel, source.FindOwner, source.TryRelease, source.Registration})
            source.Consumers[(target, 0, 0)] = true;
        source.Consumers[(source.Unregistration, 0, 0)] = false;
        source.Consumers[(reset[0].Address, 0, 0)] = false;
        source.Consumers[(destroy[0].Address, 0, 0)] = false;
        source.Consumers[(source.HeapConstructor, 4, 8432)] = false;
        return true;
    }

    private static bool UnityManagerConsumer(ElfImage image, UnityManagerSource source,
        ulong target, byte register, ulong offset, out bool clearsReturn)
    {
        clearsReturn = false;
        var key = (target, register, offset);
        if (source.Consumers.TryGetValue(key, out clearsReturn)) return true;
        if (register != 0) return false;

        // An actual RET-only observer neither retains the pointer nor overwrites it.
        if (Body(image, target, UnityManagerEmptyObserver) != null)
        { source.Consumers[key] = false; return true; }

        if (offset == 8432)
        {
            if (!UnityLinearVirtual(image, source.Backend, 16, out ulong commitEntry) ||
                Body(image, commitEntry, UnityLinearCommit) is not { } commit ||
                Body(image, commit[9].Target, UnityLinearLock) is not { } enter ||
                Body(image, commit[33].Target, UnityLinearUnlock) is not { } leave ||
                !UnityLinearSynchronization(image, enter[0].Address, leave[0].Address)) return false;
            if (Body(image, target, UnityManagerBackendReadEnter) is { } read)
            {
                if (read[25].Target != enter[34].Target ||
                    Body(image, read[10].Target, UnityBucketAtomicCompare64) == null) return false;
                clearsReturn = true;
            }
            else if (Body(image, target, UnityManagerBackendReadLeave) is { } finish)
            {
                if (finish[18].Target != finish[32].Target ||
                    Body(image, finish[18].Target, UnityBucketAtomicCompareRelease64) == null ||
                    finish[42].Target != leave[26].Target || finish[61].Target != leave[26].Target)
                    return false;
                clearsReturn = true;
            }
            else return false;
            source.Consumers[key] = clearsReturn;
            return true;
        }
        if (offset != 0) return false;
        if (Body(image, target, UnityManagerStatisticsSize) is { } used)
        {
            if (!UnityAllocatorScopedSynchronization(image, used[46].Target, used[60].Target)) return false;
            clearsReturn = true;
        }
        else if (Body(image, target, UnityManagerStatisticsReserved) is { } reserved)
        {
            if (!UnityAllocatorScopedSynchronization(image, reserved[46].Target, reserved[60].Target)) return false;
            clearsReturn = true;
        }
        else if (Body(image, target, UnityManagerSetStatsMode) is { } mode)
        {
            // The very first call still receives entry x0. Its complete thread-identity body
            // and zero-argument pthread_self protocol, not an unused-input guess, discharge it.
            if (!UnityAllocatorThreadSelection(image, mode[4].Target)) return false;
            clearsReturn = true;
        }
        else if (Body(image, target, UnityManagerLabelMap) != null ||
                 Body(image, target, UnityManagerZeroCount) != null)
            clearsReturn = true;
        else if (Body(image, target, UnityManagerTlsFlush) != null)
        {
            if (!UnityLinearVirtual(image, source.Tls, 144, out _)) return false;
            clearsReturn = true; // the first original LDR replaces manager with manager[8]
        }
        else if (Body(image, target, UnityManagerThreadCreate) != null)
        {
            if (!UnityLinearVirtual(image, source.Tls, 184, out ulong create) || create != source.TlsCreator)
                return false;
            clearsReturn = true;
        }
        else if (Body(image, target, UnityManagerReleaseUnlabelled) is { } free)
        {
            if (free[5].Target != source.FindOwner || !UnityImportedFunction(image, free[18].Target, "free"))
                return false;
            // null old payload returns immediately, leaving original r0 unchanged.
            clearsReturn = false;
        }
        else return false;
        // AllocatorByIndex intentionally is not a generic consumer. Its signed negative-index
        // path lacks a lower-bound guard. Only a complete source-bound nonnegative loop may
        // adopt that body's allocator-result fact.
        source.Consumers[key] = clearsReturn;
        return true;
    }
}
