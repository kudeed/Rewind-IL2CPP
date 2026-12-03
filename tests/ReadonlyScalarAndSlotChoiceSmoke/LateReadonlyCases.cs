using System.Buffers.Binary;
using System.Reflection;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;

internal static class LateReadonlyCases
{
    internal static (int Positive, int Negative) Run()
    {
        int positive = 0, negative = 0;
        foreach (bool cleanupOnly in new[] { false, true })
        foreach (bool loop in new[] { false, true })
        foreach ((VT width, ulong bits) in new[]
        {
            (VT.I32, 0x80000000UL), (VT.I32, 0x7FC12345UL),
            (VT.I32, 0xFF800000UL), (VT.I64, 0x8000000000000000UL),
            (VT.I64, 0xFFF8123456789ABCUL)
        })
        {
            RunCase(width, bits, cleanupOnly, loop, ""); positive++;
        }
        foreach (bool cleanupOnly in new[] { false, true })
        foreach (string rejected in new[] { "mutable", "import-overlap", "section-boundary", "dynamic-phi" })
        {
            RunCase(VT.I32, 0x7FC12345, cleanupOnly, false, rejected); negative++;
        }
        return (positive, negative);
    }

    private static void RunCase(VT width, ulong bits, bool cleanupOnly, bool loop, string rejected)
    {
        var source = new ReadonlyFixture();
        NativeImage image = source.Model.Image;
        byte[] memory = new byte[0x100];
        BinaryPrimitives.WriteUInt64LittleEndian(memory.AsSpan(4), bits);
        const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
        typeof(NativeImage).GetField("Memory", flags)!.SetValue(image, memory);
        typeof(NativeImage).GetField("MemoryBase", flags)!.SetValue(image, 0x1000UL);
        image.Sections.Clear();
        image.Sections.Add(new ImageSection(".rodata", 0x1000, rejected == "section-boundary" ? 6UL : 0x100UL,
            SectionFlags.Read | (rejected == "mutable" ? SectionFlags.Write : SectionFlags.None)));
        if (rejected == "import-overlap") image.ImportSlots[0x1000] = "unresolved import";
        var entry = new Block { Id = 0, Start = 0x9000, End = 0x9010 };
        var join = new Block { Id = loop ? 1 : 3, Start = 0x9040, End = 0x9060 };
        var fn = new Function { Address = entry.Start, End = 0x9080, Regs = RegisterModel.Arm64 };
        fn.Blocks.Add(entry);
        Node Const(long value) { Node n = fn.NewNode(Op.Const, VT.I64, null); n.Imm = value; return n; }
        Node Put(Block block, Op op, VT type, params Node[] inputs)
        {
            Node n = fn.NewNode(op, type, block, inputs); n.Addr = block.Start + (ulong)block.Nodes.Count * 4;
            block.Nodes.Add(n); return n;
        }
        void Edge(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
        Node condition = fn.NewNode(Op.Param, VT.I1, null); condition.Imm = 0; fn.Params[0] = condition;
        Node unknown = fn.NewNode(Op.Param, VT.I64, null); unknown.Imm = 1; fn.Params[1] = unknown;
        Node phi;
        Block returnedIn;
        if (loop)
        {
            var exit = new Block { Id = 2, Start = 0x9070, End = 0x9080 };
            fn.Blocks.Add(join); fn.Blocks.Add(exit);
            Edge(entry, join); Edge(join, join); Edge(join, exit);
            Put(entry, Op.Jump, VT.None);
            phi = fn.NewNode(Op.Phi, VT.I64, join);
            phi.In = [Const(0x1000), phi];
            returnedIn = exit;
        }
        else
        {
            var left = new Block { Id = 1, Start = 0x9010, End = 0x9020 };
            var right = new Block { Id = 2, Start = 0x9020, End = 0x9030 };
            fn.Blocks.Add(left); fn.Blocks.Add(right); fn.Blocks.Add(join);
            Edge(entry, left); Edge(entry, right); Edge(left, join); Edge(right, join);
            Put(entry, Op.Branch, VT.None, condition);
            Put(left, Op.Jump, VT.None); Put(right, Op.Jump, VT.None);
            phi = fn.NewNode(Op.Phi, VT.I64, join, Const(0x1000), rejected == "dynamic-phi" ? unknown : Const(0x1000));
            returnedIn = join;
        }
        join.Phis.Add(phi);
        Node address = Put(join, Op.Add, VT.I64, phi, Const(4));
        Node load = Put(join, Op.Load, width, address);
        if (loop) Put(join, Op.Branch, VT.None, condition);
        Put(returnedIn, Op.Return, VT.None, load);
        var normalizer = new Normalizer(source.Analysis);
        if (cleanupOnly) normalizer.Cleanup(fn); else normalizer.Run(fn);
        bool hasLoad = fn.Blocks.SelectMany(b => b.Nodes).Any(n => !n.Dead && n.Op == Op.Load);
        string label = $"late readonly width={width} cleanup={cleanupOnly} loop={loop} rejected={rejected}";
        if (hasLoad != (rejected.Length != 0)) throw new Exception(label + " load preservation mismatch");
        if (rejected.Length == 0)
        {
            Node returned = fn.Blocks.SelectMany(b => b.Nodes).Single(n => n.Op == Op.Return).In[0];
            if (!returned.IsConst || returned.Type != width || returned.UImm != bits)
                throw new Exception(label + " changed raw NaN/zero/infinity bits");
        }
    }
}
