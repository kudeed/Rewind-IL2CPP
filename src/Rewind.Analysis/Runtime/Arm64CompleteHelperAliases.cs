using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

/// <summary>Propagates independently known contracts through complete, argument-preserving entries.</summary>
internal static class Arm64CompleteHelperAliases
{
    internal static int Add(NativeImage image, Func<ulong, bool> isManaged, RuntimeHelpers helpers,
        IEnumerable<ulong>? knownEntries = null)
    {
        if (image.Arch != CpuArch.Arm64) return 0;
        var native = new Arm64CompleteHelperBodies(image, isManaged, knownEntries);
        var groups = new Dictionary<ulong, HashSet<ulong>>();
        foreach (ulong at in native.Sizes.Keys)
        {
            if (Arm64CompleteHelperBodies.BranchAlias(native.Body(at)) == null) continue;
            ulong root = native.ResolveBranch(at);
            if (root == 0 || root == at) continue;
            if (!groups.TryGetValue(root, out var entries)) groups.Add(root, entries = []);
            entries.Add(root);
            entries.Add(at);
        }
        // Validate every group before any mutation. A conflicting anchor must never be overwritten.
        var additions = new Dictionary<ulong, HelperInfo>();
        foreach (var (root, entries) in groups)
        {
            HelperInfo[] anchors = entries.Select(helpers.At).OfType<HelperInfo>().ToArray();
            if (anchors.Length == 0) continue;
            HelperInfo contract = anchors[0];
            if (anchors.Any(a => (a with { Name = "" }) != (contract with { Name = "" })))
                throw new InvalidDataException($"Conflicting runtime helper contracts in complete ARM64 branch-alias group at 0x{root:X}: " +
                    string.Join(", ", entries.Where(a => helpers.At(a) != null).Select(a => $"0x{a:X}={helpers.At(a)}")));
            foreach (ulong at in entries)
                if (helpers.At(at) == null) additions.Add(at, contract with { Name = contract.Name + " (complete branch alias)" });
        }
        foreach (var (at, info) in additions) helpers.Add(at, info);
        return additions.Count;
    }
}
