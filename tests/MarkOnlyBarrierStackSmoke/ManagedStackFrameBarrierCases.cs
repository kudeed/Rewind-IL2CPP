using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;

internal static class ManagedStackFrameBarrierCases
{
    internal static int Run()
    {
        int checks = 0;
        void Check(bool condition, string message)
        {
            checks++;
            if (!condition) throw new Exception(message);
        }

        HelperInfo exact = new(HelperKind.WriteBarrier, 1, false, false, "fixture")
        {
            ManagedStoreBarrierOnly = true,
            Arm64Clobbers = Arm64MarkOnlyWriteBarrierShape.Clobbers,
        };
        var fn = new Function { Address = 0x3000, Regs = RegisterModel.Arm64 };
        var block = new Block { Id = 0 };
        fn.Blocks.Add(block);
        Node sp = fn.NewNode(Op.Param, VT.I64, null);
        sp.Imm = fn.Regs.StackPointer;
        fn.Params[fn.Regs.StackPointer] = sp;
        Node Const(long value) { var n = fn.NewNode(Op.Const, VT.I64, block); n.Imm = value; return n; }
        Node Add(Node a, Node b) { var n = fn.NewNode(Op.Add, VT.I64, block, a, b); block.Nodes.Add(n); return n; }
        Node Call(Node address)
        {
            var n = fn.NewNode(Op.Call, VT.None, block, address);
            n.Addr = 0x3010;
            n.Aux = new CallInfo { Target = 0x1F2D6F8, Slots = [new(ArgSlotKind.IntReg, 0)] };
            block.Nodes.Add(n);
            return n;
        }

        Node localSlot = Add(sp, Const(32));
        Node exactCall = Call(localSlot);
        int? TypedObject(int at) => at >= 32 && at < 64 ? 32 : null;
        Check(ManagedStackFrameBarrierProof.CanElide(exactCall, localSlot, exact, fn, TypedObject, out string exactRefusal) &&
            exactRefusal.Length == 0,
            "Exact mark-only barrier on a fully covered typed stack slot was not elided.");

        Node heap = fn.NewNode(Op.Param, VT.I64, null);
        Check(!ManagedStackFrameBarrierProof.CanElide(Call(heap), heap, exact, fn, TypedObject, out string heapRefusal) &&
            heapRefusal == "address-not-entry-stack-relative",
            "Heap pointer was treated as a stack frame address or misdiagnosed.");
        Node dynamic = fn.NewNode(Op.Param, VT.I64, null);
        Node dynamicAddress = Add(sp, dynamic);
        Check(!ManagedStackFrameBarrierProof.CanElide(Call(dynamicAddress), dynamicAddress, exact, fn, TypedObject, out string dynamicRefusal) &&
            dynamicRefusal == "address-not-entry-stack-relative",
            "Dynamic stack offset was accepted or misdiagnosed.");
        Check(!ManagedStackFrameBarrierProof.CanElide(Call(localSlot), localSlot, exact with { ManagedStoreBarrierOnly = false }, fn, TypedObject, out string signatureRefusal) &&
            signatureRefusal == "not-exact-mark-only-helper-contract",
            "Signature-only barrier was accepted or misdiagnosed.");
        int? PartialObject(int at) => at >= 32 && at < 36 ? 32 : null;
        Check(!ManagedStackFrameBarrierProof.CanElide(Call(localSlot), localSlot, exact, fn, PartialObject, out string partialRefusal) &&
            partialRefusal.StartsWith("slot-crosses-frame-owner", StringComparison.Ordinal),
            "Pointer slot crossing an object boundary was accepted or misdiagnosed.");
        Check(!ManagedStackFrameBarrierProof.CanElide(Call(localSlot), localSlot, exact, fn, _ => null, out string untypedRefusal) &&
            untypedRefusal == "frame-owner-not-typed offset=32",
            "Untyped stack memory was accepted or its exact refusal reason was lost.");
        return checks;
    }
}
