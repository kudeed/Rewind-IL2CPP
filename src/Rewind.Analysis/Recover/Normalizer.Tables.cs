using Rewind.Analysis.Ir;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    /// <summary>Lookup tables longer than this stay loads, and so do those with more entries than MaxTableTests apart from the commonest.</summary>
    private const int MaxTableEntries = 256, MaxTableTests = 32;

    /// <summary>
    /// A switch that only picks a value is compiled (by clang above all) into a table of those values in
    /// read-only data, indexed by the switched value after one bounds check: <c>if (x &lt;=u K) v = table[x]</c>.
    /// The table holds constants, so a read of entry x is the choice among them that x makes; with the bound
    /// known, the read becomes that choice (selects comparing x with each index). Its entries are often the
    /// addresses of metadata slots (string literals), which the slot reads then follow.
    /// </summary>
    private bool ExpandLookupTables()
    {
        bool changed = false;
        foreach (Block b in _fn.Blocks)
        {
            for (int i = 0; i < b.Nodes.Count; i++)
            {
                Node load = b.Nodes[i];
                if (load.Dead || load.Op != Op.Load || !load.Type.IsInt()) continue;
                int size = load.Type.Bytes();
                if (!TableRead(load.In[0], size, out ulong table, out Node index)) continue;
                // The value compared with the bound: the index itself or what was widened into it.
                Node compared = index.Op is Op.ZExt or Op.SExt ? index.In[0] : index;
                if (Bound(b, index, compared) is not long last || last >= MaxTableEntries) continue;
                // String-pointer tables are often longer than the original
                // linear-choice budget, and a long linear chain cannot later
                // be canonicalized as a choice among metadata slots.
                if (size == 8 && Environment.GetEnvironmentVariable("REWIND_NO_BALANCED_LITERAL_TABLES") == null &&
                    compared.Type.Bits() is >= 8 and <= 32 &&
                    LiteralLookupTable.TryRead(program.Model.Image, table, (int)last + 1,
                        slot => program.Model.ResolveUsageSlot(slot) is { Kind: Rewind.Model.UsageKind.StringLiteral },
                        out ulong[] literalEntries))
                {
                    int position = i;
                    _replace[load] = LiteralLookupTable.BuildChoice(_fn, b, ref position, compared, literalEntries, load.Addr);
                    load.Dead = true;
                    i = position;
                    changed = true;
                    continue;
                }
                if (size == 8 && Environment.GetEnvironmentVariable("REWIND_NO_METHOD_SLOT_TABLES") == null &&
                    compared.Type.Bits() is >= 8 and <= 32 &&
                    LiteralLookupTable.TryRead(program.Model.Image, table, (int)last + 1,
                        slot => program.Model.ResolveUsageSlot(slot) is { Kind: Rewind.Model.UsageKind.MethodDef, Method: { IsStatic: true, IsAbstract: false } m } &&
                            m.Address != 0 && m.GenericParameters.Length == 0 && m.DeclaringType.GenericParameters.Length == 0,
                        out ulong[] methodEntries))
                {
                    int position = i;
                    _replace[load] = LiteralLookupTable.BuildChoice(_fn, b, ref position, compared, methodEntries, load.Addr);
                    load.Dead = true;
                    i = position;
                    changed = true;
                    continue;
                }
                var entries = new long[last + 1];
                if (!ReadTable(table, size, entries)) continue;

                // The most common entry is what is left when no index matched (the bound leaves nothing else);
                // every other entry is tested for, from the end.
                long otherwise = entries.GroupBy(v => v).OrderByDescending(g => g.Count()).ThenBy(g => Array.IndexOf(entries, g.Key)).First().Key;
                if (entries.Count(v => v != otherwise) > MaxTableTests) continue;
                int at = i;
                Node result = _b.Const(load.Type, otherwise);
                for (long e = last; e >= 0; e--)
                {
                    if (entries[e] == otherwise) continue;
                    Node k = _fn.NewNode(Op.Const, compared.Type, null);
                    k.Imm = e;
                    Node test = NewNodeAt(b, at++, Op.CmpEq, VT.I1, load.Addr, compared, k);
                    result = NewNodeAt(b, at++, Op.Select, load.Type, load.Addr, test, _b.Const(load.Type, entries[e]), result);
                }
                _replace[load] = result;
                load.Dead = true;
                i = at;
                changed = true;
            }
            b.Nodes.RemoveAll(n => n.Dead);
        }
        return changed;
    }

    /// <summary>An address that is a constant plus an index scaled by the element size.</summary>
    private static bool TableRead(Node address, int size, out ulong table, out Node index)
    {
        table = 0;
        index = null!;
        if (address.Op != Op.Add || address.Type != VT.I64) return false;
        Node scaled;
        if (address.In[1].IsConst) (scaled, table) = (address.In[0], address.In[1].UImm);
        else if (address.In[0].IsConst) (scaled, table) = (address.In[1], address.In[0].UImm);
        else return false;
        int shift = size switch { 1 => 0, 2 => 1, 4 => 2, 8 => 3, _ => -1 };
        if (shift < 0) return false;
        if (shift == 0) index = scaled;
        else if (scaled.Op == Op.Shl && scaled.In[1].IsConstValue(shift)) index = scaled.In[0];
        else if (scaled.Op == Op.Mul && scaled.In[1].IsConstValue(size)) index = scaled.In[0];
        else return false;
        // A narrower value widened: its unsigned bound then bounds the index too.
        return index.Op is Op.ZExt or Op.SExt && index.In[0].Type.IsInt() && index.In[0].Type.Bytes() <= 4;
    }

    /// <summary>
    /// The largest index the code reaching <paramref name="b"/> allows: an unsigned comparison of the index
    /// with a constant, on the edge into a chain of single-predecessor blocks ending here.
    /// </summary>
    private static long? Bound(Block b, Node index, Node compared)
    {
        // A Boolean produced by cset already proves the entire unsigned
        // domain [0,1], without a control-flow bounds check.
        if (ReadonlyScalarLoad.IsZeroOneIndex(index)) return 1;
        Block child = b;
        for (int depth = 0; depth < 4 && child.Preds.Count == 1; depth++)
        {
            Block p = child.Preds[0];
            if (p.Terminator is { Op: Op.Branch } branch && p.Succs.Count == 2 && !ReferenceEquals(p.Succs[0], p.Succs[1]))
            {
                bool taken = ReferenceEquals(p.Succs[0], child);
                Node c = branch.In[0];
                // (The same value computed again, or widened with zeros, which an unsigned comparison does not mind.)
                bool Is(Node n)
                {
                    for (int strip = 0; strip < 3; strip++)
                    {
                        if (SameValue(n, compared) || SameValue(n, index)) return true;
                        if (n.Op != Op.ZExt || n.In.Length != 1) break;
                        n = n.In[0];
                    }
                    return false;
                }
                if (c.In.Length == 2)
                {
                    long? bound = c.Op switch
                    {
                        Op.CmpLtU when !taken && c.In[0].IsConst && Is(c.In[1]) => c.In[0].Imm,       // !(K <u x): x <= K
                        Op.CmpLtU when taken && c.In[1].IsConst && Is(c.In[0]) => c.In[1].Imm - 1,    // x <u N
                        Op.CmpLeU when taken && c.In[1].IsConst && Is(c.In[0]) => c.In[1].Imm,        // x <=u K
                        Op.CmpLeU when !taken && c.In[0].IsConst && Is(c.In[1]) => c.In[0].Imm - 1,   // !(N <=u x)
                        _ => null,
                    };
                    if (bound is long k && k >= 0) return k;
                }
            }
            child = p;
        }
        return null;
    }

    /// <summary>The entries of a table that holds the same values for the life of the program.</summary>
    private bool ReadTable(ulong table, int size, long[] entries)
    {
        if (entries.Length == 0 || size is not (1 or 2 or 4 or 8) ||
            table > ulong.MaxValue - ((ulong)entries.Length * (uint)size - 1)) return false;
        NativeImage image = program.Model.Image;
        ImageSection? section = image.SectionAt(table);
        ulong last = table + (ulong)entries.Length * (uint)size - 1;
        if (section == null || !section.Contains(last)) return false;
        for (int e = 0; e < entries.Length; e++)
            if (!ReadonlyScalarLoad.TryRead(image, table + (ulong)(e * size), size, out entries[e]))
                return false;
        return true;
    }

    /// <summary>The lifter folds immutable scalar reads whose addresses are
    /// already constant. SSA can expose the same address later; preserve the
    /// exact integer bits, including floating-point NaNs and negative zero.</summary>
    private bool FoldLateReadonlyScalarLoads()
    {
        if (Environment.GetEnvironmentVariable("REWIND_NO_LATE_READONLY_SCALARS") != null)
            return false;
        bool changed = false;
        foreach (Block block in _fn.Blocks)
        {
            foreach (Node load in block.Nodes)
            {
                if (load.Dead || load.Op != Op.Load || !load.Type.IsInt() ||
                    load.In.Length != 1 || load.Aux != null ||
                    !ReadonlyScalarLoad.TryAddress(load.In[0], Resolve, out ulong address) ||
                    !ReadonlyScalarLoad.TryRead(program.Model.Image, address, load.Type.Bytes(), out long bits))
                    continue;
                _replace[load] = _b.Const(load.Type, bits);
                load.Dead = true;
                changed = true;
            }
            block.Nodes.RemoveAll(node => node.Dead);
        }
        return changed;
    }

    // ---- reads through a choice of slots ---------------------------------------------------------------

    /// <summary>
    /// Whether <paramref name="node"/> is a choice among metadata slot addresses: a slot's address, or a select or
    /// phi of such choices (perhaps widened).
    /// </summary>
    private bool IsSlotChoice(Node node) =>
        MetadataSlotChoice.IsProven(node, Resolve, IsMetadataSlot);

    /// <summary>The same choice over the slots' contents (call only when <see cref="IsSlotChoice"/> holds).</summary>
    private Node SlotRead(Node n, Dictionary<Node, Node> made)
    {
        while (n.Op is Op.ZExt or Op.SExt && n.In.Length == 1) n = n.In[0];
        if (n.IsConst) return SlotValue(n.UImm);
        if (made.TryGetValue(n, out Node? known)) return known;
        Node result;
        if (n.Op == Op.Select)
        {
            Block block = n.Block!;
            Node whenTrue = SlotRead(Resolve(n.In[1]), made), whenFalse = SlotRead(Resolve(n.In[2]), made);
            result = _fn.NewNode(Op.Select, VT.I64, block, n.In[0], whenTrue, whenFalse);
            result.Addr = n.Addr;
            int at = block.Nodes.IndexOf(n);
            block.Nodes.Insert(at < 0 ? 0 : at + 1, result);
        }
        else
        {
            Block block = n.Block!;
            result = _fn.NewNode(Op.Phi, VT.I64, block, new Node[n.In.Length]);
            made[n] = result;
            for (int i = 0; i < n.In.Length; i++) result.In[i] = SlotRead(Resolve(n.In[i]), made);
            block.Phis.Add(result);
        }
        made[n] = result;
        return result;
    }

    /// <summary>
    /// A choice of metadata slot addresses (a select or phi of constants, perhaps nested): the same choice over
    /// the slots' contents, or null.
    /// </summary>
    private Node? SlotChoice(Node slot)
    {
        if (slot.IsConst || !IsSlotChoice(slot)) return null;
        return SlotRead(slot, []);
    }

    /// <summary>
    /// Slot reads that later passes made constant (copies of a block, one per way in, with the address each
    /// way brought): the slots' values, as everywhere else.
    /// </summary>
    public void CanonicalizeSlots(Function fn)
    {
        if (!ReferenceEquals(fn, _fn)) _slotValues.Clear();
        _fn = fn;
        _b = new IrBuilder(fn);
        _result ??= new NormalizeResult();
        _replace.Clear();
        CanonicalizeSlotLoads();
        ApplyReplacements();
    }
}
