using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // MethodInfo.klass is an immutable pointer in an independently identified method record.
    // Reading it is safe in a discarded metadata-initialization path. This proves the read's
    // provenance; it does not forward an earlier ordinary load across the initializer.
    private bool InitializationMethodClassRead(Node load)
    {
        if (program.Model.Image.PointerSize != 8 || load is not { Op: Op.Load, Type: VT.I64, In.Length: 1 })
            return false;
        Node address = Resolve(load.In[0]);
        int klassAt = (program.Model.Version >= Rewind.Metadata.MetaVersion.V29_0 ? 4 : 3) * 8;
        return address is { Op: Op.Add, Type: VT.I64, In.Length: 2 } &&
            InvariantInteger(address.In[1], out ulong offset) && offset == (ulong)klassAt &&
            InitializationMethodPointer(address.In[0], 0, []);
    }

    private bool InitializationMethodPointer(Node value, int depth, HashSet<Node> active)
    {
        value = Resolve(value);
        if (depth > 16 || value.Type != VT.I64 || !active.Add(value)) return false;
        try
        {
            ulong slot;
            if (value.Op == Op.SlotValue) slot = value.UImm;
            else if (value is { Op: Op.Load, In.Length: 1 } && InvariantInteger(value.In[0], out ulong address))
                slot = address;
            else if (value.Op == Op.Phi && value.Block is { } block && value.In.Length == block.Preds.Count &&
                value.In.Length is >= 2 and <= 16)
            {
                bool seeded = false;
                foreach (Node input in value.In)
                {
                    Node incoming = Resolve(input);
                    if (ReferenceEquals(incoming, value)) continue;
                    if (!InitializationMethodPointer(incoming, depth + 1, active)) return false;
                    seeded = true;
                }
                return seeded;
            }
            else return false;
            return program.Model.ResolveUsageSlot(slot) is
                { Kind: UsageKind.MethodDef, Method: not null } or
                { Kind: UsageKind.MethodRef, MethodInst: { Method: not null } };
        }
        finally { active.Remove(value); }
    }
}
