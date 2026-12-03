using System.Runtime.CompilerServices;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    private readonly record struct UnityManagerDomainInputs(ulong Allocate, ulong Reallocate,
        ulong Release, int MaximumBytes, int Alignment);
    private sealed class UnityManagerDomainAnswers
    {
        internal readonly Dictionary<UnityManagerDomainInputs, bool> Values = [];
        internal readonly HashSet<UnityManagerDomainInputs> Active = [];
    }
    private static readonly ConditionalWeakTable<ElfImage, UnityManagerDomainAnswers> UnityManagerDomains = new();

    // Source identities, private global writers, component contracts and TLS/key lifetime are
    // conjunctive gates. The frozen image owns this cache; an in-progress proof is never success.
    private static bool UnityRequestAllocatorDomain(ElfImage image, ulong allocate, ulong reallocate,
        ulong release, int maximumBytes, int alignment)
    {
        if (alignment != UnityRequestStringAlignment || maximumBytes is < 1 or > 65536) return false;
        var key = new UnityManagerDomainInputs(allocate, reallocate, release, maximumBytes, alignment);
        var cache = UnityManagerDomains.GetValue(image, _ => new());
        lock (cache)
        {
            if (cache.Values.TryGetValue(key, out bool old)) return old;
            if (!cache.Active.Add(key)) return false;
            try
            {
                bool answer = UnityRequestAllocatorDomainCore(image, key);
                cache.Values[key] = answer;
                return answer;
            }
            finally { cache.Active.Remove(key); }
        }
    }

    private static bool UnityRequestAllocatorDomainCore(ElfImage image, UnityManagerDomainInputs inputs)
    {
        // JobTemp's internal region bookkeeping really allocates 24 bytes with label 8 and
        // alignment 16. Prove that private subrequest as well, even for a smaller outer string.
        // Warning strings use a separate 10240-byte scratch-backed allocation bound.
        int componentBytes = Math.Max(inputs.MaximumBytes, 10240);
        if (!UnityManagerAllocatorGraph(image, inputs.Allocate, inputs.Reallocate, inputs.Release,
                componentBytes, inputs.Alignment, out var source) || source == null ||
            source.Singleton == source.ArenaCursor ||
            source.ArenaStart > ulong.MaxValue - 57984 ||
            !image.TrySpan(source.Singleton, 8, out var singletonInitial) ||
            singletonInitial.IndexOfAnyExcept((byte)0) >= 0 ||
            !image.TrySpan(source.ArenaStart, 57984, out var arenaInitial) ||
            arenaInitial.IndexOfAnyExcept((byte)0) >= 0) return false;

        // The cursor's loader value is mutable. Only its exact RELA initial value and the
        // read-only pointer to the singleton are admitted as initializers. Every actual use of
        // these cells and the complete initial manager arena still requires a complete owner
        // and the value-level manager-use closure; aliases are not inferred from raw values.
        if (!UnityPrivateInitializedObjectDomain(image,
                [(source.Singleton, 8), (source.ArenaCursor, 8), (source.ArenaStart, 57984)],
                [source.PointerSlot], [source.ArenaCursor],
                range => UnityManagerOwner(image, range, source))) return false;

        // Registry pointer arrays use real labels 1 and 16 and alignment 8, independently of
        // the string's label 1/alignment 16. The complete construction/populate graph leaves
        // label 16 on the default bootstrap/debug/dual source and retains the label 1 TLS/
        // JobTemp/default fallback chain. Require the full union below for either label.
        bool RegistryBuffer(int label, int bytes, int bufferAlignment)
        {
            if (label is not (1 or 16) || bufferAlignment != 8 ||
                !UnityAllocatorBufferRequestBound(bytes, bufferAlignment)) return false;
            return UnityGuardPageAllocator(image, source.Guard) &&
                UnityDebugAllocator(image, source.Debug, bytes, bufferAlignment) &&
                UnityDynamicHeapAllocator(image, source.Heap, [source.Backend], bytes, 131072, bufferAlignment) &&
                UnityDualAllocator(image, source.Dual, source.DualConstructor, source.Heap,
                    source.Bucket, source.BucketConstructor, source.Backend, bytes, bufferAlignment, 131072) &&
                UnityLinearAllocatorDispatch(image, source.Tls, source.TlsCreator, source.Backend,
                    bytes, bufferAlignment, out _) &&
                UnityJobTempAllocator(image, source.Job, source.JobConstructor, source.Backend,
                    [source.Backend], bytes, bufferAlignment,
                    (entry, innerLabel, innerBytes, innerAlignment) =>
                        entry == source.Bookkeeping && innerLabel == 8 && innerBytes == 24 && innerAlignment == 16,
                    (warningAllocate, warningResize, warningRelease, warningLog, warningBytes, warningAlignment) =>
                        warningAllocate == source.Allocate && warningResize == source.Reallocate &&
                        warningRelease == source.Release && warningLog == source.WarningLog &&
                        warningBytes == 10240 && warningBytes <= componentBytes && warningAlignment == 16);
        }

        // The key proof binds the real .init_array constructor, all setters/deleters, complete
        // callback ordering and a closed finite node set. Its approval callback is checked even
        // on cache hits. No TLS-null assumption or allocator-domain result is cached as a key fact.
        return UnityLinearAllocatorTlsDomain(image, source.Tls, source.TlsCreator, source.Backend,
            componentBytes, inputs.Alignment, source.Allocate, source.Reallocate, source.Release,
            RegistryBuffer, out source.TlsInitializer);
    }
}
