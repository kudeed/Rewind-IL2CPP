using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

/// <summary>Array-class allocation, anchored by the complete public NewSpecific tail wrapper.</summary>
internal static class Arm64ArrayAllocationShapes
{
    internal static int Add(NativeImage image, Func<ulong, bool> isManaged, RuntimeHelpers helpers, IEnumerable<ulong>? knownEntries = null)
    {
        if (image.Arch != CpuArch.Arm64 || !image.Exports.TryGetValue("il2cpp_array_new_specific", out ulong api)) return 0;
        var native = new Arm64CompleteHelperBodies(image, isManaged, knownEntries);
        A64Instruction[] exported = native.Body(api);
        if (exported.Length != 1 || !Arm64CompleteHelperBodies.TailBranch(exported[0])) return 0;
        ulong target = native.ResolveBranch(api);
        if (target == 0 || target == api) return 0;
        // NewSpecific takes an array class. New takes an element class, and NewFull takes dimensions;
        // neither contract is inferred from the similar public name or from a call to the same runtime.
        var found = new Dictionary<ulong, bool> { [target] = false };
        for (int pass = 0; pass < 8; pass++)
        {
            int before = found.Count;
            foreach (var (at, size) in native.Sizes)
            {
                if (found.ContainsKey(at) || size is not (4 or 8)) continue;
                A64Instruction[] body = native.Body(at);
                if (body.Length == 1 && Arm64CompleteHelperBodies.TailBranch(body[0]) && found.TryGetValue(body[0].Target, out bool narrow))
                    found.Add(at, narrow);
                // This write zeroes the upper half of x1. It is not a transparent branch alias.
                else if (body.Length == 2 && body[0].Word == 0x2A0103E1U && Arm64CompleteHelperBodies.TailBranch(body[1]) &&
                    found.ContainsKey(body[1].Target)) found.Add(at, true);
            }
            if (found.Count == before) break;
        }
        int added = 0;
        foreach (var (at, narrow) in found)
        {
            var info = new HelperInfo(HelperKind.SzArrayNew, 2, false, true,
                "array-class allocation (complete il2cpp_array_new_specific tail contract)") { ArrayLengthUInt32 = narrow, ArrayLengthNeedsRangeProof = true };
            HelperInfo? existing = helpers.At(at);
            if (existing == null) { helpers.Add(at, info); added++; }
            else if (existing is { Kind: HelperKind.SzArrayNew, IntArgs: 2, NoReturn: false, ReturnsValue: true } &&
                (existing.ArrayLengthUInt32 != narrow || !existing.ArrayLengthNeedsRangeProof))
            { helpers.Add(at, existing with { ArrayLengthUInt32 = narrow, ArrayLengthNeedsRangeProof = true }); added++; }
        }
        return added;
    }
}
