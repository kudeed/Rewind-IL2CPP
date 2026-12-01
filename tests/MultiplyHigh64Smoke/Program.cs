using System.Numerics;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;

internal static class Program
{
    private static int checks;
    private static readonly BigInteger Mask = (BigInteger.One << 64) - 1;
    private static void Check(bool condition, string label)
    {
        checks++;
        if (!condition) throw new InvalidOperationException(label);
    }

    private static ulong Oracle(ulong a, ulong b, bool signed)
    {
        BigInteger x = signed ? new BigInteger(unchecked((long)a)) : new BigInteger(a);
        BigInteger y = signed ? new BigInteger(unchecked((long)b)) : new BigInteger(b);
        return (ulong)(((x * y) >> 64) & Mask);
    }

    private static ulong Evaluate(Node result, Node a, Node b, ulong av, ulong bv)
    {
        var values = new Dictionary<Node, ulong> { [a] = av, [b] = bv };
        ulong Value(Node node)
        {
            if (values.TryGetValue(node, out ulong cached)) return cached;
            ulong A(int index) => Value(node.In[index]);
            ulong value = node.Op switch
            {
                Op.Const => node.UImm,
                Op.Add => unchecked(A(0) + A(1)),
                Op.Sub => unchecked(A(0) - A(1)),
                Op.Mul => unchecked(A(0) * A(1)),
                Op.And => A(0) & A(1),
                Op.ShrU => A(0) >> (int)A(1),
                Op.ShrS => unchecked((ulong)(unchecked((long)A(0)) >> (int)A(1))),
                _ => throw new InvalidOperationException("unexpected operation " + node.Op),
            };
            values[node] = value;
            return value;
        }
        return Value(result);
    }

    private static (Function Fn, Block Block, Node A, Node B, Node Product, Node Return) Make(bool signed)
    {
        var fn = new Function { Address = 0x1000, End = 0x1010 };
        var block = new Block { Id = 0, Start = 0x1000, End = 0x1010, Scope = 0 };
        fn.Blocks.Add(block);
        fn.TryRegions.Add(new TryRegionInfo { Index = 0 });
        Node a = fn.NewNode(Op.Param, VT.I64, null);
        Node b = fn.NewNode(Op.Param, VT.I64, null);
        a.Imm = 0; b.Imm = 1;
        fn.Params.Add(0, a); fn.Params.Add(1, b);
        Node product = fn.NewNode(signed ? Op.MulHiS : Op.MulHiU, VT.I64, block, a, b);
        product.Addr = 0x1004;
        Node ret = fn.NewNode(Op.Return, VT.None, block, product);
        ret.Addr = 0x1008;
        block.Nodes.AddRange([product, ret]);
        return (fn, block, a, b, product, ret);
    }

    private static void Main()
    {
        ulong[] edge = [0, 1, 2, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF,
            0x100000000, 0x100000001, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000,
            0x8000000000000001, 0xFFFFFFFF00000000, 0xFFFFFFFFFFFFFFFE, ulong.MaxValue];
        foreach (bool signed in new[] { false, true })
        {
            var f = Make(signed);
            Check(MultiplyHigh64.Run(f.Fn) == 1, "lower exact 64-bit high product");
            Check(ReferenceEquals(f.Return.In[0], f.Product), "original result identity remains live");
            Check(f.Product.Addr == 0x1004 && f.Block.Scope == 0, "native PC and EH scope unchanged");
            Check(f.Block.Nodes.Last() == f.Return && f.Block.Nodes.Count(n => n.IsEffect) == 1,
                "no new call, load, store or control effect");
            Check(!f.Block.Nodes.Any(n => n.Op is Op.MulHiS or Op.MulHiU), "no unresolved high product remains");
            Check(MultiplyHigh64.Run(f.Fn) == 0, "second application is idempotent");
            foreach (ulong a in edge)
                foreach (ulong b in edge)
                    Check(Evaluate(f.Product, f.A, f.B, a, b) == Oracle(a, b, signed),
                        "full-width edge/carry/sign arithmetic");

            var random = new Random(0x5A1764);
            var buffer = new byte[16];
            for (int i = 0; i < 10000; i++)
            {
                random.NextBytes(buffer);
                ulong a = BitConverter.ToUInt64(buffer, 0), b = BitConverter.ToUInt64(buffer, 8);
                Check(Evaluate(f.Product, f.A, f.B, a, b) == Oracle(a, b, signed),
                    "independent BigInteger full-product oracle");
            }

            // Inputs are existing effect nodes, not expressions to be expanded.
            // More consumers must not create more producers or alter their order.
            var effects = Make(signed);
            effects.A.Op = Op.Call; effects.A.Aux = new CallInfo { Target = 0x2000 };
            effects.A.Block = effects.Block; effects.A.Addr = 0x1000;
            effects.B.Op = Op.Load; effects.B.In = [effects.A];
            effects.B.Block = effects.Block; effects.B.Addr = 0x1002;
            effects.Block.Nodes.InsertRange(0, [effects.A, effects.B]);
            Node[] before = effects.Block.Nodes.Where(n => n.IsEffect).ToArray();
            Check(MultiplyHigh64.Run(effects.Fn) == 1, "effect-produced values lower");
            Check(effects.Block.Nodes.Where(n => n.IsEffect).SequenceEqual(before),
                "call/load/return identities and order are exact, including in EH scope");
        }

        Action<Node>[] invalid = [
            n => n.Type = VT.I32,
            n => n.In[0].Type = VT.I32,
            n => n.In[1].Type = VT.F64,
            n => n.Aux = new object(),
            n => n.Imm = 1,
            n => n.In = [n.In[0]],
            n => n.Dead = true,
            n => n.In[0].Dead = true,
            n => n.In = [n, n.In[1]],
            n => n.Block = new Block(),
        ];
        foreach (Action<Node> mutate in invalid)
        {
            var f = Make(true);
            mutate(f.Product);
            int nodeCount = f.Block.Nodes.Count;
            Check(MultiplyHigh64.Run(f.Fn) == 0, "malformed or unsupported input stays unresolved");
            Check(f.Block.Nodes.Count == nodeCount && f.Product.Op == Op.MulHiS,
                "rejection creates no partial arithmetic");
        }
        Console.WriteLine($"MULTIPLY_HIGH_64_SMOKE_PASS checks={checks}; BigInteger_cases=20392");
    }
}
