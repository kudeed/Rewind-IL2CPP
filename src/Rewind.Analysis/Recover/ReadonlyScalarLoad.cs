using Rewind.Analysis.Ir;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

/// <summary>Exact scalar bits from immutable image data, including loads whose
/// constant address or Boolean table bound appeared only after SSA construction.</summary>
public static class ReadonlyScalarLoad
{
    public static bool TryRead(NativeImage image, ulong address, int size, out long bits)
    {
        bits = 0;
        if (size is not (1 or 2 or 4 or 8) || address > ulong.MaxValue - (uint)(size - 1) ||
            image.SectionAt(address) is not { IsExecutable: false } section ||
            (section.Flags & (SectionFlags.Read | SectionFlags.ZeroFill)) != SectionFlags.Read ||
            !section.Contains(address + (uint)(size - 1)) || !image.IsMapped(address, size))
            return false;
        // A range can start in RELRO and end in mutable memory. Prove every byte,
        // and reject an overlapping import slot even if its section is read-only.
        if (section.IsWritable)
            for (int i = 0; i < size; i++)
                if (!image.IsReadOnlyAfterLoad(address + (uint)i)) return false;
        int pointerSize = image.PointerSize;
        if (pointerSize is not (4 or 8)) return false;
        ulong firstPossibleSlot = address >= (uint)(pointerSize - 1)
            ? address - (uint)(pointerSize - 1) : 0;
        ulong lastByte = address + (uint)(size - 1);
        for (ulong at = firstPossibleSlot; ; at++)
        {
            if (image.ImportSlots.ContainsKey(at)) return false;
            if (at == lastByte) break;
        }
        bits = size switch
        {
            1 => image.U8(address),
            2 => image.U16(address),
            4 => image.U32(address),
            _ => unchecked((long)image.U64(address)),
        };
        return true;
    }

    /// <summary>Full-width constant address arithmetic; no truncation,
    /// load, runtime producer, or cyclic expression is assumed constant.</summary>
    public static bool TryAddress(Node address, Func<Node, Node> resolve, out ulong value)
    {
        int budget = 32;
        return Visit(address, 0, out value);
        bool Visit(Node node, int depth, out ulong result)
        {
            result = 0;
            if (--budget < 0 || depth > 8) return false;
            node = resolve(node);
            if (node.Dead || node.Aux != null || node.Type != VT.I64) return false;
            if (node.Op == Op.Const && node.In.Length == 0)
            {
                result = node.UImm;
                return true;
            }
            if (node.Op is not (Op.Add or Op.Sub) || node.In.Length != 2 ||
                !Visit(node.In[0], depth + 1, out ulong left) ||
                !Visit(node.In[1], depth + 1, out ulong right)) return false;
            result = node.Op == Op.Add ? unchecked(left + right) : unchecked(left - right);
            return true;
        }
    }

    /// <summary>cset is zero extension of an I1 predicate. Sign extension
    /// instead yields 0/-1 and must not justify a two-entry table.</summary>
    public static bool IsZeroOneIndex(Node index)
    {
        for (int depth = 0; depth < 8; depth++)
        {
            if (index.Dead || index.Aux != null) return false;
            if (index.Type == VT.I1) return true;
            if (index.Op != Op.ZExt || index.In.Length != 1 ||
                !index.Type.IsInt() || !index.In[0].Type.IsInt() ||
                index.In[0].Type.Bits() >= index.Type.Bits()) return false;
            index = index.In[0];
        }
        return false;
    }
}
