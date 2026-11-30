using Rewind.Analysis.Ir;

// Entirely synthetic SSA. No original image/metadata, native method or model is read.
internal static class MixedScratchLoadRangeCases
{
    internal static void Add(Function fn, Node sp, Block originalEntry, string mode)
    {
        var prefix = new List<Block>();
        Block B() { var b = new Block(); prefix.Add(b); return b; }
        void Edge(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
        Node C(long value, VT type = VT.I64) { var n = fn.NewNode(Op.Const, type, null); n.Imm = value; return n; }
        Node N(Block block, Op op, VT type, params Node[] inputs)
        { var n = fn.NewNode(op, type, block, inputs); block.Nodes.Add(n); return n; }
        Node Parameter(int register, VT type)
        { var n = fn.NewNode(Op.Param, type, null); n.Imm = register; fn.Params[register] = n; return n; }
        Node index = Parameter(5, VT.I32), lengthBits = Parameter(6, VT.I16);
        Node choice = fn.Params[3];
        Node Load(Block block, Node value, int baseOffset = -304, int shift = 2)
        {
            Node extended = N(block, Op.SExt, VT.I64, value);
            Node scaled = N(block, Op.Shl, VT.I64, extended, C(shift, VT.I8));
            Node storage = N(block, Op.Add, VT.I64, sp, C(baseOffset));
            Node intermediate = N(block, Op.Add, VT.I64, storage, scaled);
            Node address = N(block, Op.Add, VT.I64, intermediate, C(4));
            N(block, Op.Load, VT.I32, address);
            return address;
        }
        if (mode is "phi-edge" or "phi-unknown" or "phi-edge-inverted")
        {
            Block seed = B(), head = B(), back = B();
            Node initial = mode == "phi-unknown" ? index : N(seed, Op.ZExt, VT.I32, lengthBits);
            Node phi = fn.NewNode(Op.Phi, VT.I32, head); head.Phis.Add(phi);
            Node item = N(head, Op.Add, VT.I32, phi, C(-2, VT.I32));
            Load(head, item);
            Node step = N(head, Op.Add, VT.I32, phi, C(-1, VT.I32));
            phi.In = [initial, step];
            N(seed, Op.Jump, VT.None); Edge(seed, head);
            N(head, Op.Branch, VT.None, choice); Edge(head, originalEntry); Edge(head, back);
            Node test = N(back, Op.CmpLeS, VT.I1, C(2, VT.I32), step);
            N(back, Op.Branch, VT.None, test);
            if (mode == "phi-edge-inverted") { Edge(back, originalEntry); Edge(back, head); }
            else { Edge(back, head); Edge(back, originalEntry); }
        }
        else if (mode is "no-guard" or "negative-signed" or "overflow-i32" or "overflow-i64")
        {
            Block use = B();
            Node value = index;
            if (mode != "no-guard")
            {
                value = N(use, Op.ZExt, VT.I32, lengthBits);
                if (mode == "negative-signed") value = N(use, Op.Add, VT.I32, value, C(-2000, VT.I32));
                if (mode == "overflow-i32") value = N(use, Op.Add, VT.I32, value, C(int.MaxValue, VT.I32));
            }
            Load(use, value, shift: mode == "overflow-i64" ? 48 : 2);
            N(use, Op.Jump, VT.None); Edge(use, originalEntry);
        }
        else
        {
            bool bypass = mode == "edge-not-dominating";
            Block? dispatch = bypass ? B() : null;
            Block guard = B(), use = B();
            if (dispatch != null)
            {
                Block bypassBlock = B();
                N(dispatch, Op.Branch, VT.None, choice); Edge(dispatch, guard); Edge(dispatch, bypassBlock);
                N(bypassBlock, Op.Jump, VT.None); Edge(bypassBlock, use);
            }
            Node test;
            if (mode == "positive-signed") test = N(guard, Op.CmpLeS, VT.I1, index, C(0, VT.I32));
            else
            {
                Node upper = mode == "wide-upper" ? Parameter(7, VT.I32) : N(guard, Op.ZExt, VT.I32, lengthBits);
                test = N(guard, Op.CmpLeU, VT.I1, upper, index);
            }
            N(guard, Op.Branch, VT.None, test); Edge(guard, originalEntry); Edge(guard, use);
            Node selected = mode == "positive-signed" ? N(use, Op.Add, VT.I32, index, C(-1, VT.I32)) : index;
            Node address = Load(use, selected, baseOffset: mode == "scratch-intersection" ? -5454 : -304);
            if (mode == "unknown-call")
            {
                Node call = N(use, Op.Call, VT.None, address); call.Aux = new CallInfo { Indirect = true };
            }
            if (mode == "dynamic-write") N(use, Op.Store, VT.None, address, C(7, VT.I32));
            if (mode == "escaped-address") N(use, Op.Store, VT.None, C(0x12340000), address);
            N(use, Op.Jump, VT.None); Edge(use, originalEntry);
        }
        fn.Blocks.InsertRange(0, prefix);
        for (int i = 0; i < fn.Blocks.Count; i++) fn.Blocks[i].Id = i;
    }
}
