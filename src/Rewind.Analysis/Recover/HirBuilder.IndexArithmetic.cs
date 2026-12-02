using System.Numerics;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Index arithmetic happens in the native address domain. In particular, retain the original
    // extension and any saved value before normalizing the IL stack to an explicit 64-bit integer.
    private HExpr WideIndexValue(Node node)
    {
        HExpr value = IntValue(node);
        bool unsigned = IsUnsigned(value.Type);
        return new HConv(unsigned ? HConvKind.U8 : HConvKind.I8, value) { Type = unsigned ? _ulong : _long };
    }

    // Coinductive divisibility is valid only for grounded cycles. Check every reachable
    // component, so a seeded outer phi cannot conceal a separate seedless inner cycle.
    private static bool GroundedIndexGraph(Node root)
    {
        var nodes = new HashSet<Node>();
        var users = new Dictionary<Node, List<Node>>();
        var grounded = new HashSet<Node>();
        var remaining = new Dictionary<Node, int>();
        var pending = new Stack<Node>();
        pending.Push(root);
        while (pending.TryPop(out Node? node))
        {
            if (!nodes.Add(node)) continue;
            if (nodes.Count > 256 || node.Dead || node.Op == Op.Undef || !node.Type.IsInt()) return false;
            int arity = node.Op switch
            {
                Op.ZExt or Op.SExt or Op.Trunc or Op.Neg => 1,
                Op.Add or Op.Sub or Op.Mul or Op.Shl or Op.ShrS or Op.ShrU => 2,
                Op.Select => 3,
                Op.Phi => node.In.Length == 0 ? -1 : node.In.Length,
                _ => 0
            };
            if (arity < 0 || arity > 0 && node.In.Length != arity) return false;
            if (arity == 0) { grounded.Add(node); continue; }
            if (node.Op is Op.ZExt or Op.SExt or Op.Trunc)
            {
                int from = node.In[0].Type.Bits(), to = node.Type.Bits();
                if (!node.In[0].Type.IsInt() || (node.Op == Op.Trunc ? from <= to : from >= to)) return false;
            }
            else if (node.Op == Op.Select)
            {
                if (node.In[0].Type != VT.I1 || node.In[1].Type != node.Type || node.In[2].Type != node.Type) return false;
            }
            else if (node.Op is Op.Shl or Op.ShrS or Op.ShrU)
            {
                if (node.In[0].Type != node.Type || !node.In[1].Type.IsInt()) return false;
            }
            else if (node.In.Any(input => input.Type != node.Type)) return false;
            remaining[node] = node.In.Length;
            foreach (Node input in node.In)
            {
                if (!users.TryGetValue(input, out List<Node>? uses)) users[input] = uses = [];
                uses.Add(node);
                pending.Push(input);
            }
        }
        var ready = new Queue<Node>(grounded);
        while (ready.TryDequeue(out Node? node))
            if (users.TryGetValue(node, out List<Node>? uses))
                foreach (Node user in uses)
                    if ((user.Op == Op.Phi || --remaining[user] == 0) && grounded.Add(user)) ready.Enqueue(user);
        return grounded.Count == nodes.Count;
    }

    private readonly record struct IndexRange(BigInteger Low, BigInteger High);

    private static IndexRange IndexDomain(Node node, bool unsigned)
    {
        int bits = node.Type.IsInt() ? node.Type.Bits() : 64;
        if (unsigned || bits == 1) return new(BigInteger.Zero, (BigInteger.One << bits) - 1);
        BigInteger half = BigInteger.One << (bits - 1);
        return new(-half, half - 1);
    }

    private static bool InsideIndexRange(IndexRange value, IndexRange domain) =>
        value.Low >= domain.Low && value.High <= domain.High;

    // Only a bounded proof is needed here. An unproved value or loop keeps its entire native domain;
    // it never supplies a guessed bound to justify cancellation of an overflowing multiplication.
    private IndexRange NativeIndexRange(Node node, bool unsigned, int depth)
    {
        IndexRange domain = IndexDomain(node, unsigned);
        if (depth > 12 || node.Dead || !node.Type.IsInt()) return domain;
        if (node.IsConst)
        {
            BigInteger value = unsigned || node.Type == VT.I1 ? new(node.UImm) : new(IrBuilder.SImm(node));
            return new(value, value);
        }
        if (node.Op is Op.ZExt or Op.SExt or Op.Trunc && node.In.Length == 1)
        {
            IndexRange source = NativeIndexRange(node.In[0], node.Op == Op.ZExt || node.Op == Op.Trunc && unsigned, depth + 1);
            if (node.Op == Op.SExt && unsigned && source.High < 0)
            {
                BigInteger modulus = BigInteger.One << node.Type.Bits();
                source = new(source.Low + modulus, source.High + modulus);
            }
            return InsideIndexRange(source, domain) ? source : domain;
        }
        if (node.Op is Op.ShrU or Op.ShrS && node.In.Length == 2 && node.In[1].IsConst &&
            node.In[1].UImm < (ulong)node.Type.Bits() && node.In[0].Type == node.Type)
        {
            int shift = (int)node.In[1].UImm;
            IndexRange source = NativeIndexRange(node.In[0], node.Op == Op.ShrU, depth + 1);
            IndexRange shifted = new(source.Low >> shift, source.High >> shift);
            if (unsigned && shifted.High < 0)
            {
                BigInteger modulus = BigInteger.One << node.Type.Bits();
                shifted = new(shifted.Low + modulus, shifted.High + modulus);
            }
            return InsideIndexRange(shifted, domain) ? shifted : domain;
        }
        if (TryBoundedIndexPhi(node, depth, out IndexRange induction)) return induction;
        if (node.Op == Op.Select && node.In.Length == 3)
        {
            IndexRange a = NativeIndexRange(node.In[1], unsigned, depth + 1);
            IndexRange b = NativeIndexRange(node.In[2], unsigned, depth + 1);
            return new(BigInteger.Min(a.Low, b.Low), BigInteger.Max(a.High, b.High));
        }
        if (!UnwrappedIndexRange(node, unsigned, depth, out IndexRange range)) return domain;
        if (InsideIndexRange(range, domain)) return range;
        return unsigned && TryUnsignedIndexTranslation(node, depth, domain, out IndexRange translated)
            ? translated : domain;
    }

    // A native Add with a negative constant is also an exact unsigned subtraction when the
    // source range proves it cannot underflow. Its unsigned literal sum may carry once, but
    // the resulting bits have this bounded range. This only proves a value range; the
    // original operation, saved result and separate native-multiplication proof are retained.
    private bool TryUnsignedIndexTranslation(Node node, int depth, IndexRange domain, out IndexRange range)
    {
        range = default;
        if (node.Dead || node.Op != Op.Add || node.Type != VT.I64 || node.In.Length != 2 ||
            node.In.Any(input => input.Dead || input.Type != VT.I64)) return false;
        int literal = node.In[1].IsConst ? 1 : 0;
        Node amount = node.In[literal];
        if (!amount.IsConst || IrBuilder.SImm(amount) >= 0) return false;
        BigInteger offset = new(IrBuilder.SImm(amount));
        IndexRange source = NativeIndexRange(node.In[1 - literal], true, depth + 1);
        range = new(source.Low + offset, source.High + offset);
        return InsideIndexRange(range, domain);
    }

    private bool UnwrappedIndexRange(Node node, bool unsigned, int depth, out IndexRange range)
    {
        range = default;
        if (depth > 12 || !node.Type.IsInt() || node.In.Length == 0) return false;
        if (node.Op is not (Op.Add or Op.Sub or Op.Mul or Op.Neg or Op.Shl)) return false;
        IndexRange a = NativeIndexRange(node.In[0], unsigned, depth + 1);
        if (node.Op == Op.Neg) { range = new(-a.High, -a.Low); return true; }
        if (node.In.Length != 2) return false;
        if (node.Op == Op.Shl)
        {
            if (!node.In[1].IsConst || node.In[1].UImm >= (ulong)node.Type.Bits()) return false;
            BigInteger factor = BigInteger.One << (int)node.In[1].UImm;
            range = new(a.Low * factor, a.High * factor);
            return true;
        }
        IndexRange b = NativeIndexRange(node.In[1], unsigned, depth + 1);
        switch (node.Op)
        {
            case Op.Add: range = new(a.Low + b.Low, a.High + b.High); return true;
            case Op.Sub: range = new(a.Low - b.High, a.High - b.Low); return true;
            case Op.Mul:
            {
                BigInteger aa = a.Low * b.Low, ab = a.Low * b.High, ba = a.High * b.Low, bb = a.High * b.High;
                range = new(BigInteger.Min(BigInteger.Min(aa, ab), BigInteger.Min(ba, bb)),
                    BigInteger.Max(BigInteger.Max(aa, ab), BigInteger.Max(ba, bb)));
                return true;
            }
            default: return false;
        }
    }

    /// <summary>
    /// Divisibility of the actual native value, after its original-width wrapping. A factor survives
    /// wrapping only when it divides the native modulus, or when the operation cannot wrap.
    /// </summary>
    private bool AlwaysMultiple(Node node, long divisor, bool unsigned, HashSet<(Node Node, long Divisor, bool Unsigned)> assumed, int depth)
    {
        if (depth > 24 || divisor <= 0 || node.Dead || !node.Type.IsInt() ||
            depth == 0 && !GroundedIndexGraph(node)) return false;
        if (divisor == 1) return true;
        if (node.IsConst) return unsigned ? node.UImm % (ulong)divisor == 0 : IrBuilder.SImm(node) % divisor == 0;
        bool modulo = ((BigInteger.One << node.Type.Bits()) % divisor).IsZero;
        bool Child(Node child, long factor = 0, bool? sign = null) =>
            AlwaysMultiple(child, factor == 0 ? divisor : factor, sign ?? unsigned, assumed, depth + 1);
        switch (node.Op)
        {
            case Op.ZExt:
                if (!unsigned && !modulo &&
                    NativeIndexRange(node.In[0], true, 0).High > IndexDomain(node, false).High) return false;
                return Child(node.In[0], sign: true);
            case Op.SExt:
                if (unsigned && !modulo && NativeIndexRange(node.In[0], false, 0).Low < 0) return false;
                return Child(node.In[0], sign: false);
            case Op.Trunc:
                if (!modulo && !InsideIndexRange(NativeIndexRange(node.In[0], unsigned, 0), IndexDomain(node, unsigned))) return false;
                return Child(node.In[0]);
            case Op.ShrU or Op.ShrS when node.In.Length == 2 && node.In[1].IsConst &&
                node.In[1].UImm < (ulong)node.Type.Bits() && node.In[0].Type == node.Type:
            {
                // A right shift is exact division only after proving the discarded bits are zero.
                // Preserve the original shift's signed interpretation, including unsigned consumers
                // of arithmetic shifts: a changed integer interpretation must preserve this modulus.
                bool sourceUnsigned = node.Op == Op.ShrU;
                if (unsigned != sourceUnsigned && !modulo &&
                    !InsideIndexRange(NativeIndexRange(node, sourceUnsigned, 0), IndexDomain(node, unsigned))) return false;
                BigInteger required = (BigInteger)divisor << (int)node.In[1].UImm;
                return required <= long.MaxValue && Child(node.In[0], (long)required, sourceUnsigned);
            }
            case Op.Select:
                return Child(node.In[1]) && Child(node.In[2]);
            case Op.Phi:
            {
                if (node.In.Length == 0) return false;
                var claim = (node, divisor, unsigned);
                if (assumed.Contains(claim)) return true;
                var before = new HashSet<(Node Node, long Divisor, bool Unsigned)>(assumed);
                assumed.Add(claim);
                foreach (Node input in node.In)
                    if (!Child(input)) { assumed.IntersectWith(before); return false; }
                return true;
            }
        }
        if (!modulo && (!UnwrappedIndexRange(node, unsigned, 0, out IndexRange result) ||
            !InsideIndexRange(result, IndexDomain(node, unsigned)))) return false;
        switch (node.Op)
        {
            case Op.Neg: return Child(node.In[0]);
            case Op.Add or Op.Sub:
                return Child(node.In[0]) && Child(node.In[1]) ||
                    AffineIndexMultiple(node, divisor, unsigned, assumed, depth + 1);
            case Op.Mul:
                for (int side = 0; side < 2; side++)
                    if (node.In[side].IsConst)
                    {
                        BigInteger factor = unsigned ? new(node.In[side].UImm) : new(IrBuilder.SImm(node.In[side]));
                        long shared = (long)BigInteger.GreatestCommonDivisor(divisor, BigInteger.Abs(factor));
                        return Child(node.In[1 - side], divisor / shared);
                    }
                return Child(node.In[0]) || Child(node.In[1]);
            case Op.Shl when node.In[1].IsConst && node.In[1].UImm < (ulong)node.Type.Bits():
                long sharedShift = (long)BigInteger.GreatestCommonDivisor(divisor, BigInteger.One << (int)node.In[1].UImm);
                return Child(node.In[0], divisor / sharedShift);
            default: return false;
        }
    }
    // A divisibility proof can combine coefficients of the same SSA value (x + 2*x), while the emitted
    // quotient must still read the original, possibly saved sum. This never reconstructs an operand.
    private bool AffineIndexMultiple(Node root, long divisor, bool unsigned,
        HashSet<(Node Node, long Divisor, bool Unsigned)> assumed, int depth)
    {
        if (depth > 24) return false;
        var coefficients = new Dictionary<Node, BigInteger>();
        var pending = new Stack<(Node Node, BigInteger Factor)>();
        pending.Push((root, BigInteger.One));
        BigInteger constant = BigInteger.Zero;
        bool modulo = ((BigInteger.One << root.Type.Bits()) % divisor).IsZero;
        int budget = 96;
        while (pending.Count != 0)
        {
            var (node, factor) = pending.Pop();
            if (factor.IsZero) continue;
            if (node.IsConst)
            {
                BigInteger value = unsigned ? new(node.UImm) : new(IrBuilder.SImm(node));
                constant += factor * value;
                continue;
            }
            bool expand = node.Type == root.Type && budget-- > 0 &&
                (modulo || UnwrappedIndexRange(node, unsigned, 0, out IndexRange range) &&
                    InsideIndexRange(range, IndexDomain(node, unsigned)));
            if (expand && node.Op is Op.Add or Op.Sub)
            {
                pending.Push((node.In[0], factor));
                pending.Push((node.In[1], node.Op == Op.Add ? factor : -factor));
            }
            else if (expand && node.Op == Op.Neg) pending.Push((node.In[0], -factor));
            else if (expand && node.Op == Op.Mul && (node.In[0].IsConst || node.In[1].IsConst))
            {
                int side = node.In[0].IsConst ? 0 : 1;
                BigInteger multiple = unsigned ? new(node.In[side].UImm) : new(IrBuilder.SImm(node.In[side]));
                pending.Push((node.In[1 - side], factor * multiple));
            }
            else if (expand && node.Op == Op.Shl && node.In[1].IsConst && node.In[1].UImm < (ulong)root.Type.Bits())
                pending.Push((node.In[0], factor * (BigInteger.One << (int)node.In[1].UImm)));
            else coefficients[node] = coefficients.GetValueOrDefault(node) + factor;
        }
        CombineShiftedIndexAtoms(coefficients, divisor, unsigned, assumed, depth + 1);
        if (!(constant % divisor).IsZero) return false;
        foreach (var (node, factor) in coefficients)
        {
            if (factor.IsZero) continue;
            long shared = (long)BigInteger.GreatestCommonDivisor(divisor, BigInteger.Abs(factor));
            long missing = divisor / shared;
            if (missing == 1) continue;
            if (ReferenceEquals(node, root) || !AlwaysMultiple(node, missing, unsigned, assumed, depth + 1)) return false;
        }
        return true;
    }

    // x >> 31 and x >> 32 are related only when the exact same x has 32 zero low bits.
    // Combine such coefficients for divisibility; emission still reads the original native sum and
    // its saved SSA value. Separate loads, different shift signs, and unproved low bits never merge.
    private void CombineShiftedIndexAtoms(Dictionary<Node, BigInteger> coefficients, long divisor,
        bool unsigned, HashSet<(Node Node, long Divisor, bool Unsigned)> assumed, int depth)
    {
        if (depth > 24) return;
        var groups = coefficients.Keys.Where(node => node.Op is Op.ShrU or Op.ShrS &&
            node.In.Length == 2 && node.In[1].IsConst && node.Type.IsInt() &&
            node.In[0].Type == node.Type && node.In[1].UImm < (ulong)node.Type.Bits())
            .GroupBy(node => (Source: node.In[0], Kind: node.Op)).Select(group => group.ToArray()).ToArray();
        foreach (Node[] group in groups)
        {
            if (group.Length < 2) continue;
            Node largest = group.OrderByDescending(node => node.In[1].UImm).First();
            int shift = (int)largest.In[1].UImm;
            if (shift >= 63) continue;
            bool sourceUnsigned = largest.Op == Op.ShrU;
            bool modulo = ((BigInteger.One << largest.Type.Bits()) % divisor).IsZero;
            if (unsigned != sourceUnsigned && !modulo && group.Any(node =>
                !InsideIndexRange(NativeIndexRange(node, sourceUnsigned, 0), IndexDomain(node, unsigned)))) continue;
            if (!AlwaysMultiple(largest.In[0], 1L << shift, sourceUnsigned, assumed, depth + 1)) continue;
            BigInteger combined = BigInteger.Zero;
            foreach (Node node in group)
            {
                combined += coefficients[node] << (shift - (int)node.In[1].UImm);
                coefficients.Remove(node);
            }
            coefficients[largest] = combined;
        }
    }

}
