using System.Reflection;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class PhiCases
{
    private static (Fixture Fixture, HMethod Body, Node Phi) Build(bool unsigned, long step, long scale,
        bool forceNarrow = false)
    {
        var fixture = new Fixture(unsigned ? IndexShape.Unsigned64 : IndexShape.Signed64);
        var fn = new Function { Regs = RegisterModel.Arm64, Address = 0x5000, End = 0x5300 };
        var entry = new Block { Id = 0, Start = 0x5000, End = 0x5100 };
        var loop = new Block { Id = 1, Start = 0x5100, End = 0x5200 };
        var exit = new Block { Id = 2, Start = 0x5200, End = 0x5300 };
        fn.Blocks.AddRange([entry, loop, exit]);
        Node Param(int register)
        {
            Node node = fn.NewNode(Op.Param, VT.I64, null); node.Imm = register;
            fn.Params[register] = node; return node;
        }
        Node Add(Block block, Op op, VT type, params Node[] args)
        {
            Node node = fn.NewNode(op, type, block, args);
            node.Addr = block.Start + (ulong)block.Nodes.Count * 4; block.Nodes.Add(node); return node;
        }
        Node Const(Block block, long value, VT type = VT.I64)
        { Node node = Add(block, Op.Const, type); node.Imm = value; return node; }
        Node pointer = Param(0), incoming = Param(1);
        // The input is an SSA arithmetic node, so the Phi is declared before its managed
        // meaning is known. Its variable still has the native I64 storage width.
        Node seed = Add(entry, Op.Add, VT.I64, incoming, Const(entry, 0));
        Node zero = Const(entry, 0, VT.I32);
        Add(entry, Op.Jump, VT.None);
        entry.Succs.Add(loop); loop.Preds.Add(entry); loop.Preds.Add(loop);
        Node cursor = fn.NewNode(Op.Phi, VT.I64, loop), count = fn.NewNode(Op.Phi, VT.I32, loop);
        loop.Phis.AddRange([cursor, count]);
        Node offset = scale == 1 ? cursor : Add(loop, Op.Mul, VT.I64, cursor, Const(loop, scale));
        Node address = Add(loop, Op.Add, VT.I64, pointer, offset);
        Node next = Add(loop, Op.Add, VT.I64, cursor, Const(loop, step));
        Node nextCount = Add(loop, Op.Add, VT.I32, count, Const(loop, 1, VT.I32));
        Node condition = Add(loop, Op.CmpLtS, VT.I1, nextCount, Const(loop, 3, VT.I32));
        Add(loop, Op.Branch, VT.None, condition);
        loop.Succs.AddRange([loop, exit]); exit.Preds.Add(loop);
        cursor.In = [seed, next]; count.In = [zero, nextCount];
        Add(exit, Op.Return, VT.None, address);
        Dictionary<Node, TypeSig>? known = forceNarrow ?
            new() { [cursor] = fixture.Model.Sigs.Primitive(Il2CppTypeEnum.I4) } : null;
        HMethod body = new HirBuilder(fixture.Analysis, new LiftedMethod { Method = fixture.Caller,
            Abi = fixture.Analysis.Abi.For(fixture.Caller, [], []), Function = fn,
            Normalization = new NormalizeResult() }, knownPhiTypes: known).Build();
        return (fixture, body, cursor);
    }

    internal static unsafe int Run()
    {
        int cases = 0;
        foreach (bool unsigned in new[] { false, true })
        foreach ((long step, long scale) in new[] { (1L, 64L), (64L, 1L), (12L, 1L) })
        {
            var (fixture, body, _) = Build(unsigned, step, scale);
            Program.Check(body.Problems.Count == 0, "declared native I64 cursor remains valid: " +
                string.Join("; ", body.Problems));
            Program.Check(body.Locals.Any(v => v.Type is PrimitiveSig { Element: Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 }) &&
                body.Locals.Any(v => v.Type is PrimitiveSig { Element: Il2CppTypeEnum.I4 }),
                "native address induction stays 64-bit while separate loop counter stays 32-bit");
            using var emitted = new Emitted(fixture, body);
            object[] values = unsigned ?
                new ulong[] { 0, 1, 2147483584, 2147483648, 4294967296, 0x8000000000000000UL }.Cast<object>().ToArray() :
                new long[] { -4294967296, -2147483649, -1, 0, 2147483584, 2147483648, 4294967296 }.Cast<object>().ToArray();
            foreach (object input in values)
            {
                const ulong start = 0x10000000000;
                ulong initial = unsigned ? (ulong)input : unchecked((ulong)(long)input);
                ulong expected = unchecked(start + (initial + 2 * (ulong)step) * (ulong)scale);
                object pointer = Pointer.Box((void*)start, emitted.PacketType.MakePointerType());
                ulong actual = (ulong)Pointer.Unbox(emitted.Run.Invoke(null, [pointer, input])!);
                Program.Check(actual == expected, "I64 loop cursor crosses Int32 boundary without narrowing");
                cases++;
            }
        }
        var (_, refused, _) = Build(false, 64, 1, forceNarrow: true);
        Program.Check(refused.Problems.Any(p => p.Contains("pointer index has no exact 64-bit integer meaning",
            StringComparison.Ordinal)), "already declared Int32 induction is not repaired by late conv.i8");
        return cases;
    }
}
