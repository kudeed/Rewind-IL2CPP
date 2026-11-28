namespace Rewind.Analysis.Hir;

public static class NativeArgumentMapping
{
    // The supported contract omits only original formal zero. More general
    // permutations/elisions must not silently reuse ordinary positional rules.
    public static bool OmitsFirst(int[] map, int actualCount, int originalCount) =>
        originalCount > 0 && actualCount == originalCount - 1 && map.Length == actualCount &&
        map.Select((formal, actual) => formal == actual + 1).All(equal => equal);

    public static bool Same(HCall one, HCall two) =>
        one.NativeArgumentMap == null ? two.NativeArgumentMap == null :
        two.NativeArgumentMap != null && one.NativeArgumentMap.SequenceEqual(two.NativeArgumentMap);
}
