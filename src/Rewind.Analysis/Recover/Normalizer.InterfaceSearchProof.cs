using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    private bool FastInterfaceEntry(Node entry, InterfaceInputContract contract, Cfg cfg)
    {
        if (!InterfaceLinear(entry, out long displacement, out Dictionary<Node, long> terms) ||
            terms.Count != 2) return false;
        Node? klass = terms.FirstOrDefault(pair => pair.Value == 1 &&
            InterfaceObjectClass(pair.Key, contract.Object)).Key;
        Node? offset = terms.FirstOrDefault(pair => pair.Value == 16).Key;
        if (klass == null || offset == null || ReferenceEquals(klass, offset)) return false;
        Node read = Resolve(offset);
        if (read is not { Op: Op.SExt, Type: VT.I64, In.Length: 1 }) return false;
        read = Resolve(read.In[0]);
        if (read is { Op: Op.Add, Type: VT.I32, In.Length: 2, Aux: null })
        {
            // Codegen also adds the known interface slot in W before extending the index.
            // Recognize that exact native operation; do not algebraically move a truncation
            // or arbitrary signed value across the extension.
            if (displacement != program.Klass.VTable) return false;
            if (Resolve(read.In[0]).IsConstValue(contract.Slot)) read = Resolve(read.In[1]);
            else if (Resolve(read.In[1]).IsConstValue(contract.Slot)) read = Resolve(read.In[0]);
            else return false;
        }
        else if (displacement != program.Klass.VTable + 16L * contract.Slot) return false;
        if (read is not { Op: Op.Load, Type: VT.I32, In.Length: 1, Block: { } block } ||
            !OrdinaryTableRead(read) || !cfg.IsReachable(block)) return false;
        foreach (Block guard in cfg.ReversePostOrder)
        {
            if (guard.Terminator is not { Op: Op.Branch, In.Length: 1 } branch ||
                guard.Succs.Count != 2 || ReferenceEquals(guard.Succs[0], guard.Succs[1])) continue;
            Node test = Resolve(branch.In[0]);
            if (test.Op is not (Op.CmpEq or Op.CmpNe) || test.In.Length != 2) continue;
            Block success = guard.Succs[test.Op == Op.CmpEq ? 0 : 1];
            if (success.Preds.Count != 1 || !ReferenceEquals(success.Preds[0], guard) ||
                !cfg.Dominates(success, block)) continue;
            for (int side = 0; side < 2; side++)
            {
                Node compared = Resolve(test.In[side]);
                if (!InterfacePointerRead(compared) ||
                    KnownDispatchInterface(test.In[1 - side])?.Key != contract.Interface.Key ||
                    !InterfaceAddressesApart(read.In[0], compared.In[0], 8) ||
                    !InterfacePairAddress(compared.In[0], contract.Object, guard, cfg)) continue;
                return true;
            }
        }
        return false;
    }

    // Exact 64-bit pointer arithmetic; truncation, signed reinterpretation and checked arithmetic
    // are not algebraically discarded. Coefficients and constants must fit without overflow.
    private bool InterfaceLinear(Node root, out long constant, out Dictionary<Node, long> terms)
    {
        long total = 0;
        var collected = new Dictionary<Node, long>();
        int budget = 128;
        bool Visit(Node raw, long scale, int depth)
        {
            Node node = Resolve(raw);
            if (--budget < 0 || depth > 24 || node.Dead || node.Type != VT.I64) return false;
            try
            {
                if (node.IsConst) { total = checked(total + checked(IrBuilder.SImm(node) * scale)); return true; }
                if (node.Aux == null && node.In.Length == 2)
                {
                    if (node.Op == Op.Add)
                        return Visit(node.In[0], scale, depth + 1) && Visit(node.In[1], scale, depth + 1);
                    if (node.Op == Op.Sub)
                        return Visit(node.In[0], scale, depth + 1) && Visit(node.In[1], checked(-scale), depth + 1);
                    if (node.Op == Op.Mul)
                    {
                        if (node.In[1].IsConst) return Visit(node.In[0], checked(scale * IrBuilder.SImm(node.In[1])), depth + 1);
                        if (node.In[0].IsConst) return Visit(node.In[1], checked(scale * IrBuilder.SImm(node.In[0])), depth + 1);
                    }
                    if (node.Op == Op.Shl && node.In[1].IsConst && node.In[1].UImm < 7)
                        return Visit(node.In[0], checked(scale * (1L << (int)node.In[1].UImm)), depth + 1);
                }
                long coefficient = checked(collected.GetValueOrDefault(node) + scale);
                if (coefficient == 0) collected.Remove(node); else collected[node] = coefficient;
                return collected.Count <= 4;
            }
            catch (OverflowException) { return false; }
        }
        bool valid = Visit(root, 1, 0);
        constant = total; terms = collected;
        return valid;
    }

    private bool InterfaceAddressesApart(Node left, Node right, long distance)
    {
        if (!InterfaceLinear(left, out long a, out Dictionary<Node, long> x) ||
            !InterfaceLinear(right, out long b, out Dictionary<Node, long> y) || x.Count != y.Count ||
            x.Any(pair => !y.TryGetValue(pair.Key, out long other) || pair.Value != other)) return false;
        try { return checked(a - b) == distance; }
        catch (OverflowException) { return false; }
    }

    private bool InterfacePairAddress(Node address, Node obj, Block comparedAt, Cfg cfg)
    {
        if (!InterfaceLinear(address, out long extra, out Dictionary<Node, long> terms)) return false;
        // A pointer induction, starting at interfaceOffsets (+8 when the offset member is the
        // cursor) and advancing by exactly one native pair on each bounded iteration.
        if (terms.Count == 1 && terms.First() is { Value: 1, Key: { Op: Op.Phi } cursor } &&
            cursor.Block is { } loop && cursor.In.Length == 2 && loop.Preds.Count == 2)
        {
            for (int seed = 0; seed < 2; seed++)
            {
                if (!InterfaceStep(cursor.In[1 - seed], cursor, 16) ||
                    !InterfaceLinear(cursor.In[seed], out long first, out Dictionary<Node, long> origin) ||
                    origin.Count != 1 || origin.First() is not { Value: 1, Key: var table } ||
                    !InterfacePointerRead(table) || !InterfaceMember(table.In[0], obj, program.Klass.InterfaceOffsets)) continue;
                try
                {
                    if (checked(first + extra) == 0 && BoundedInterfaceWalk(cursor, seed, obj, comparedAt, cfg)) return true;
                }
                catch (OverflowException) { }
            }
            return false;
        }
        Node? basis = terms.FirstOrDefault(pair => pair.Value == 1 && InterfacePointerRead(pair.Key) &&
            InterfaceMember(pair.Key.In[0], obj, program.Klass.InterfaceOffsets)).Key;
        if (basis == null || extra != 0) return false;
        terms.Remove(basis);
        if (terms.Count == 0) return InterfaceNonemptyBefore(obj, comparedAt, cfg);
        if (terms.Count != 1 || terms.First() is not { Value: 16, Key: var index }) return false;
        index = InterfaceCounter(index);
        if (index is not { Op: Op.Phi, Block: { } header, In.Length: 2 } || header.Preds.Count != 2) return false;
        for (int seed = 0; seed < 2; seed++)
            if (Resolve(index.In[seed]).IsConstValue(0) && InterfaceStep(index.In[1 - seed], index, 1) &&
                BoundedInterfaceWalk(index, seed, obj, comparedAt, cfg)) return true;
        return false;
    }

    private Node InterfaceCounter(Node raw)
    {
        Node node = Resolve(raw);
        for (int depth = 0; depth < 4 && node.Op is Op.ZExt or Op.SExt; depth++)
        {
            if (node.In.Length != 1 || node.Type.Bits() < node.In[0].Type.Bits() || node.In[0].Type.Bits() < 32) break;
            node = Resolve(node.In[0]);
        }
        return node;
    }

    private bool InterfaceStep(Node raw, Node induction, int amount)
    {
        Node node = InterfaceCounter(raw);
        if (node.In.Length != 2 || node.Type != induction.Type || node.Aux != null) return false;
        return node.Op == Op.Add &&
            (ReferenceEquals(InterfaceCounter(node.In[0]), induction) && node.In[1].IsConstValue(amount) ||
             ReferenceEquals(InterfaceCounter(node.In[1]), induction) && node.In[0].IsConstValue(amount)) ||
            node.Op == Op.Sub && ReferenceEquals(InterfaceCounter(node.In[0]), induction) && node.In[1].IsConstValue(-amount);
    }

    private bool InterfaceCount(Node raw, Node obj)
    {
        Node node = Resolve(raw);
        for (int depth = 0; node.Op is Op.ZExt or Op.SExt or Op.Trunc; depth++)
        {
            if (depth == 8 || node.In.Length != 1 || node.Type.Bits() < 16 ||
                node.In[0].Type.Bits() < 16 || node.Op == Op.SExt && node.In[0].Type.Bits() == 16) return false;
            node = Resolve(node.In[0]);
        }
        return node is { Op: Op.Load, Type: VT.I16, In.Length: 1 } && OrdinaryTableRead(node) &&
            !A64Decoder.Decode(program.Model.Image.U32(node.Addr), node.Addr).Signed &&
            InterfaceMember(node.In[0], obj, program.Klass.InterfaceOffsetsCount);
    }

    private bool InterfaceNonemptyBefore(Node obj, Block at, Cfg cfg)
    {
        foreach (Block guard in cfg.ReversePostOrder)
        {
            if (guard.Terminator is not { Op: Op.Branch, In.Length: 1 } branch || guard.Succs.Count != 2) continue;
            Node test = Resolve(branch.In[0]);
            if (test.In.Length != 2 || test.Op is not (Op.CmpEq or Op.CmpNe)) continue;
            Node? count = test.In[0].IsConstValue(0) ? test.In[1] : test.In[1].IsConstValue(0) ? test.In[0] : null;
            if (count == null || !InterfaceCount(count, obj)) continue;
            Block arm = guard.Succs[test.Op == Op.CmpNe ? 0 : 1];
            if (arm.Preds.Count == 1 && ReferenceEquals(arm.Preds[0], guard) && cfg.Dominates(arm, at)) return true;
        }
        return false;
    }

    private bool BoundedInterfaceWalk(Node cursor, int seed, Node obj, Block comparedAt, Cfg cfg)
    {
        Block loop = cursor.Block!;
        if (!ValidInterfaceInduction(cursor, cfg) || !cfg.Dominates(loop, comparedAt) ||
            !InterfaceNonemptyBefore(obj, loop, cfg)) return false;
        Block back = loop.Preds[1 - seed];
        if (back.Terminator is not { Op: Op.Branch, In.Length: 1 } branch || back.Succs.Count != 2) return false;
        Node test = Resolve(branch.In[0]);
        if (test.Op is not (Op.CmpEq or Op.CmpNe) || test.In.Length != 2) return false;
        // This edge repeats only while the remaining uint16-derived count exceeds one.
        Block repeats = back.Succs[test.Op == Op.CmpNe ? 0 : 1];
        if (!ReferenceEquals(repeats, loop)) return false;
        foreach (Node remaining in loop.Phis)
        {
            if (!ValidInterfaceInduction(remaining, cfg) || remaining.In.Length != 2 || !InterfaceCount(remaining.In[seed], obj) ||
                !InterfaceStep(remaining.In[1 - seed], remaining, -1)) continue;
            bool Last(Node a, Node b) => b.IsConstValue(1) && ReferenceEquals(InterfaceCounter(a), remaining) ||
                b.IsConstValue(0) && InterfaceStep(a, remaining, -1);
            if (Last(test.In[0], test.In[1]) || Last(test.In[1], test.In[0])) return true;
        }
        return false;
    }
    private bool ValidInterfaceInduction(Node phi, Cfg cfg)
    {
        if (phi is not { Op: Op.Phi, Dead: false, In.Length: 2, Block: { } block } ||
            phi.Type is not (VT.I32 or VT.I64) || !block.Phis.Contains(phi) || !cfg.IsReachable(block) ||
            block.Preds.Count != 2 || ReferenceEquals(block.Preds[0], block.Preds[1])) return false;
        for (int i = 0; i < 2; i++)
        {
            Block predecessor = block.Preds[i]; Node input = Resolve(phi.In[i]);
            if (!cfg.IsReachable(predecessor) || !predecessor.Succs.Contains(block) || input.Dead || input.Type != phi.Type) return false;
            if (input.IsConst && input.In.Length == 0 && input.Aux == null) continue;
            if (input.Block is not { } definition || !cfg.Dominates(definition, predecessor) ||
                !(input.Op == Op.Phi ? definition.Phis : definition.Nodes).Contains(input)) return false;
        }
        return true;
    }
}
