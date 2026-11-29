using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private static Node ByteIndexAtom(Node value)
    {
        for (int depth = 0; depth < 8 && value.Op is Op.ZExt or Op.SExt && value.Type == VT.I64 &&
             value.In.Length == 1 && value.In[0].Type == VT.I32; depth++) value = value.In[0];
        return value;
    }

    // A bounded affine proof only. The emitted index continues to read its original SSA snapshot.
    // All intermediate coefficients/offsets are small enough that a proved 0..Int32.MaxValue index
    // cannot wrap 64-bit arithmetic; 32-bit arithmetic is kept as an indivisible original value.
    private bool ByteIndexForm(Node value, long multiplier, Dictionary<Node, long> terms, ref long constant, int depth = 0)
    {
        if (depth > 24 || multiplier is < -1048576 or > 1048576) return false;
        if (value.IsConst)
        {
            long part = IrBuilder.SImm(value);
            if (part is < -1048576 or > 1048576) return false;
            long next = constant + part * multiplier;
            if (next is < -1048576 or > 1048576) return false;
            constant = next; return true;
        }
        if (value.Type == VT.I64 && value.In.Length == 2)
        {
            if (value.Op is Op.Add or Op.Sub)
                return ByteIndexForm(value.In[0], multiplier, terms, ref constant, depth + 1) &&
                    ByteIndexForm(value.In[1], value.Op == Op.Sub ? -multiplier : multiplier, terms, ref constant, depth + 1);
            Node left = value.In[0], right = value.In[1];
            if (value.Op == Op.Mul && left.IsConst) (left, right) = (right, left);
            long factor = value.Op == Op.Shl && right.IsConst && right.UImm <= 20 ? 1L << (int)right.UImm
                : value.Op == Op.Mul && right.IsConst ? IrBuilder.SImm(right) : 0;
            if (factor is > 0 and <= 1048576)
                return ByteIndexForm(left, multiplier * factor, terms, ref constant, depth + 1);
        }
        Node atom = ByteIndexAtom(value);
        if (atom.Type is not (VT.I32 or VT.I64)) return false;
        long coefficient = terms.GetValueOrDefault(atom) + multiplier;
        if (coefficient is < -1048576 or > 1048576) return false;
        if (coefficient == 0) terms.Remove(atom); else terms[atom] = coefficient;
        return terms.Count <= 1;
    }

    private bool ByteBufferAddressForm(Node value, Node allocation, Node count,
        Dictionary<Node, long> terms, ref long constant, HashSet<Node> active, int depth = 0)
    {
        if (depth > 32 || !active.Add(value)) return false;
        try
        {
            if (SameByteBuffer(value, allocation, count, [])) return true;
            if (_refLoads.TryGetValue(value, out Node? parked))
                return ByteBufferAddressForm(parked, allocation, count, terms, ref constant, active, depth + 1);
            if (value.Type != VT.I64 || value.In.Length != 2 || value.Op is not (Op.Add or Op.Sub)) return false;
            for (int side = 0; side < (value.Op == Op.Sub ? 1 : 2); side++)
            {
                var proposed = new Dictionary<Node, long>(terms); long extra = constant;
                if (!ByteBufferAddressForm(value.In[side], allocation, count, proposed, ref extra, active, depth + 1) ||
                    !ByteIndexForm(value.In[1 - side], value.Op == Op.Sub ? -1 : 1, proposed, ref extra)) continue;
                terms.Clear(); foreach (var pair in proposed) terms[pair.Key] = pair.Value;
                constant = extra; return true;
            }
            return false;
        }
        finally { active.Remove(value); }
    }

    private Node ByteLengthAtom(Node value)
    {
        value = ByteIndexAtom(value);
        return value is { Op: Op.Trunc, Type: VT.I32, In.Length: 1 } && ByteBufferArrayLength(value.In[0])
            ? value.In[0] : value;
    }

    private bool SameByteLength(Node first, Node second)
    {
        first = ByteLengthAtom(first); second = ByteLengthAtom(second);
        if (ReferenceEquals(first, second)) return true;
        // Managed array length is immutable. Reloads agree only for the very same captured array
        // SSA value; structurally similar mutable field reads or unrelated phis do not identify it.
        return ByteBufferArrayLength(first) && ByteBufferArrayLength(second) &&
            MetadataAddress(first.In[0], out Node? a, out long x) &&
            MetadataAddress(second.In[0], out Node? b, out long y) && x == y && ReferenceEquals(a, b) &&
            a!.Op is not (Op.Phi or Op.Select);
    }

    private bool ByteLengthNonzero(Node length, Block at, Block? edge = null)
    {
        foreach (Block test in _fn.Blocks)
        {
            if (test.Terminator is not { Op: Op.Branch, In.Length: 1 } branch || test.Succs.Count != 2 ||
                ReferenceEquals(test.Succs[0], test.Succs[1]) ||
                branch.In[0] is not { Op: Op.CmpEq or Op.CmpNe, In.Length: 2 } condition) continue;
            Node value = condition.In[0], zero = condition.In[1];
            if (value.IsConstValue(0)) (value, zero) = (zero, value);
            if (!zero.IsConstValue(0) || !SameByteLength(ByteBufferZeroKey(value), length)) continue;
            Block yes = test.Succs[condition.Op == Op.CmpNe ? 0 : 1];
            if (ReferenceEquals(test, at) && edge != null && ReferenceEquals(yes, edge) ||
                !ReferenceEquals(test, at) && yes.Preds.Count == 1 && ReferenceEquals(yes.Preds[0], test) && _cfg.Dominates(yes, at)) return true;
        }
        return false;
    }

    private bool ByteIndexBelowLength(Node index, Node length, Node use)
    {
        index = ByteIndexAtom(index);
        if (use.Block == null || !ByteBufferArrayLength(ByteLengthAtom(length))) return false;
        foreach (Block test in _fn.Blocks)
        {
            if (test.Terminator is not { Op: Op.Branch, In.Length: 1 } branch || test.Succs.Count != 2 ||
                ReferenceEquals(test.Succs[0], test.Succs[1]) || branch.In[0] is not { In.Length: 2 } comparison) continue;
            bool unsigned = comparison.Op is Op.CmpLtU or Op.CmpLeU;
            if (!unsigned && (comparison.Op is not (Op.CmpLtS or Op.CmpLeS) || NativeIndexRange(index, false, 0).Low < 0)) continue;
            bool left = ReferenceEquals(ByteIndexAtom(comparison.In[0]), index) && SameByteLength(comparison.In[1], length);
            bool right = ReferenceEquals(ByteIndexAtom(comparison.In[1]), index) && SameByteLength(comparison.In[0], length);
            int way = left && comparison.Op is Op.CmpLtU or Op.CmpLtS ? 0
                : right && comparison.Op is Op.CmpLeU or Op.CmpLeS ? 1 : -1;
            if (way < 0) continue;
            Block yes = test.Succs[way];
            if (yes.Preds.Count == 1 && ReferenceEquals(yes.Preds[0], test) && _cfg.Dominates(yes, use.Block)) return true;
        }
        return false; // an unguarded or merely correlated counter needs a separate proof
    }

    private readonly Dictionary<Node, bool> _byteBufferSingleLifetimes = [];
    private bool ByteBufferSingleLifetime(Node allocation)
    {
        if (_byteBufferSingleLifetimes.TryGetValue(allocation, out bool known)) return known;
        if (allocation.Block == null) return false;
        var before = new HashSet<Block>();
        var pending = new Stack<Block>(); pending.Push(allocation.Block);
        while (pending.TryPop(out Block? block))
        {
            if (!before.Add(block)) continue;
            if (before.Count > 4096) return _byteBufferSingleLifetimes[allocation] = false;
            foreach (Block predecessor in block.Preds) pending.Push(predecessor);
        }
        // A phi may otherwise carry an older allocation while the same SSA count is evaluated
        // again for another iteration. Do not borrow the new count for that old address.
        return _byteBufferSingleLifetimes[allocation] = !allocation.Block.Succs.Any(before.Contains);
    }

    private bool TryDynamicByteBufferAccess(Node user, int input, out long upperExclusive)
    {
        upperExclusive = 0;
        if (_dynamicByteBuffers.Count == 0 || user.Dead || user.Block == null ||
            !_fn.Blocks.Contains(user.Block) || !user.Block.Nodes.Contains(user) || (uint)input >= (uint)user.In.Length) return false;
        foreach (var (allocation, buffer) in _dynamicByteBuffers)
        {
            if (!ByteBufferSingleLifetime(allocation)) continue;
            var terms = new Dictionary<Node, long>(); long offset = 0;
            if (!ByteBufferAddressForm(user.In[input], allocation, buffer.Bytes, terms, ref offset, [])) continue;
            if (user.Op == Op.Call && offset == 0 && terms.Count == 0 && BlockCopies.Of(user, _p.Helpers) is { } copy &&
                ReferenceEquals(copy.Size, buffer.Bytes) && (input == copy.DestinationInput || copy.IsCopy && input == copy.OperandInput))
            { upperExclusive = buffer.UpperExclusive; return true; }
            if (input != 0 || user.Op is not (Op.Load or Op.Store)) continue;
            int width = user.Op == Op.Load ? user.Type.Bytes() : user.In[1].Type.Bytes();
            if (width is not (1 or 2 or 4 or 8) || offset < 0 || !PlainMemoryPartOperation(user, width)) continue;
            var countTerms = new Dictionary<Node, long>(); long countConstant = 0;
            if (!ByteIndexForm(buffer.Bytes, 1, countTerms, ref countConstant) || countConstant != 0 || countTerms.Count != 1) continue;
            var count = countTerms.Single(); Node length = ByteLengthAtom(count.Key); long stride = count.Value;
            if (stride <= 0 || !ByteBufferArrayLength(length)) continue;
            bool within = terms.Count == 0
                ? offset + width <= stride && ByteLengthNonzero(length, user.Block)
                : terms.Single() is var index && index.Value > 0 && index.Value <= stride && offset + width <= stride &&
                    ByteIndexBelowLength(index.Key, length, user);
            if (!within) continue;
            upperExclusive = buffer.UpperExclusive; return true;
        }
        return false;
    }
}
