using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

/// <summary>Exact complete return-register constants; proves native behavior without guessing managed identity.</summary>
internal sealed class Arm64LeafConstants(NativeImage image, IEnumerable<ulong> knownEntries)
{
    private readonly Lazy<Arm64CompleteHelperBodies> _bodies = new(() =>
        new Arm64CompleteHelperBodies(image, _ => false, knownEntries));
    private readonly Dictionary<ulong, long?> _values = [];

    internal long? At(ulong address)
    {
        if (image.Arch != CpuArch.Arm64 || address == 0) return null;
        if (_values.TryGetValue(address, out long? known)) return known;
        long? value = Prove(address);
        _values.Add(address, value);
        return value;
    }

    private long? Prove(ulong address)
    {
        var seen = new HashSet<ulong>();
        for (int depth = 0; depth < 8 && seen.Add(address); depth++)
        {
            // Never decode/cache arbitrary large managed bodies just to reject a leaf shape.
            if (!_bodies.Value.Sizes.TryGetValue(address, out int size) || size is not (4 or 8 or 12)) return null;
            A64Instruction[] body = _bodies.Value.Body(address);
            if (body.Length * 4 != size) return null;
            if (Arm64CompleteHelperBodies.BranchAlias(body) is { } onward)
            {
                address = onward;
                continue;
            }
            int offset = body.Length == 3 && body[0].Word == 0xD503245FU ? 1 : 0;
            if (body.Length != offset + 2 || body[^1].Word != 0xD65F03C0U) return null;
            A64Instruction set = body[offset];
            if (set.Rd != 0 || set.Op is not (A64Op.MovZ or A64Op.MovN)) return null;
            ulong bits = (ulong)set.Imm << set.Amount;
            if (set.Op == A64Op.MovN) bits = ~bits;
            if (!set.Is64) bits &= uint.MaxValue;
            return unchecked((long)bits);
        }
        return null;
    }
}
