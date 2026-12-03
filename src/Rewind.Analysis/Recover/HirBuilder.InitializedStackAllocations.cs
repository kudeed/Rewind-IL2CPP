using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<Node, IndexedFrameBuffer> _fixedStackAllocations = [];
    private readonly HashSet<Node> _fixedStackInitializers = [];

    // A fixed-size stackalloc remains an allocation even when the optimizer folds its address to
    // entry-SP + constant. Its original reservation, not an element store, establishes the extent.
    private bool NativeFixedStackReservation(Node value, int bytes)
    {
        if (value.Block == null || value.Addr < _fn.Address || value.Addr >= _fn.End ||
            (value.Addr & 3) != 0 || _fn.End - value.Addr < 4 || !_m.Image.TrySpan(value.Addr, 4, out _)) return false;
        A64Instruction subtract = A64Decoder.Decode(_m.Image.U32(value.Addr), value.Addr);
        if (subtract.Op != A64Op.SubImm || !subtract.Is64 || subtract.SetFlags || subtract.Imm != bytes ||
            subtract.Rd == A64Instruction.Zr || subtract.Rn == A64Instruction.Zr) return false;
        bool Preserves(A64Instruction instruction, byte register)
        {
            if (instruction.Op is A64Op.Str or A64Op.Stp)
                return instruction.Mode is A64Mode.Offset or A64Mode.RegOffset;
            if (instruction.Op is A64Op.Ldr or A64Op.Ldp)
                return (instruction.Mode is A64Mode.Offset or A64Mode.RegOffset) &&
                    (instruction.Vector || instruction.Rd != register && instruction.Rd != A64Instruction.Sp &&
                        (instruction.Op != A64Op.Ldp || instruction.Ra != register && instruction.Ra != A64Instruction.Sp));
            if (instruction.Op is A64Op.Adr or A64Op.Adrp or A64Op.AddImm or A64Op.SubImm or A64Op.MovZ or A64Op.MovN or A64Op.MovK)
                return !instruction.SetFlags && instruction.Rd != register && instruction.Rd != A64Instruction.Sp;
            return instruction.Op == A64Op.Nop && instruction.Word == 0xD503201F;
        }
        // The source must be the live SP or a short, unmodified ordinary copy of it. In particular,
        // an arbitrary frame local minus n is not evidence of a separate native allocation.
        if (subtract.Rn != A64Instruction.Sp)
        {
            bool copied = false;
            for (int count = 1; count <= 6 && value.Addr >= value.Block.Start + (ulong)count * 4; count++)
            {
                ulong pc = value.Addr - (ulong)count * 4;
                A64Instruction prior = A64Decoder.Decode(_m.Image.U32(pc), pc);
                if (prior.Op == A64Op.AddImm && prior.Is64 && !prior.SetFlags && prior.Imm == 0 &&
                    prior.Rd == subtract.Rn && prior.Rn == A64Instruction.Sp) { copied = true; break; }
                if (!Preserves(prior, subtract.Rn)) return false;
            }
            if (!copied) return false;
        }
        if (subtract.Rd == A64Instruction.Sp) return true;
        for (int count = 1; count <= 4 && value.Block.End > value.Addr && value.Block.End - value.Addr > (ulong)count * 4; count++)
        {
            ulong pc = value.Addr + (ulong)count * 4;
            A64Instruction next = A64Decoder.Decode(_m.Image.U32(pc), pc);
            if (next.Op == A64Op.AddImm && next.Is64 && !next.SetFlags && next.Imm == 0 &&
                next.Rd == A64Instruction.Sp && next.Rn == subtract.Rd) return true;
            if (!Preserves(next, subtract.Rd)) return false;
        }
        return false;
    }

    private bool ProveInitializedStackAllocation(FrameObject frame, HashSet<Node> initializers, out Node? allocation)
    {
        allocation = null;
        if (_ptr != 8 || _m.Image is not ElfImage { Arch: CpuArch.Arm64 } || frame.Offset >= 0 ||
            frame.Size is < 8 or > 4096 || (frame.Size & 15) != 0 || (long)frame.Offset + frame.Size > 0 ||
            _fn.TryRegions.Count != 0 || _p.ExceptionInfo(_fn.Address) is { TryBlocks.Count: > 0 }) return false;
        int start = frame.Offset, end = start + frame.Size;
        Node[] nodes = _fn.Blocks.SelectMany(block => block.Phis.Concat(block.Nodes)).Where(node => !node.Dead).ToArray();
        Node[] reservations = nodes.Where(node => node.Type == VT.I64 && node.Op is Op.Add or Op.Sub &&
            IsFrameAddress(node, out int offset) && offset == start && NativeFixedStackReservation(node, frame.Size)).ToArray();
        if (reservations.Length != 1) return false;
        Node reserved = reservations[0];
        // Re-entering a native reservation can reuse the same address after SP restoration. Without
        // a complete cross-iteration escape proof, do not replace that reuse by repeated locallocs.
        var pending = new Queue<Block>(reserved.Block!.Succs);
        var reached = new HashSet<Block>();
        while (pending.TryDequeue(out Block? block))
        {
            if (ReferenceEquals(block, reserved.Block)) return false;
            if (!reached.Add(block)) continue;
            foreach (Block next in block.Succs) pending.Enqueue(next);
        }
        Node[] clears = nodes.Where(node => node.Op == Op.Call &&
            BlockCopies.Of(node, _p.Helpers) is { IsCopy: false } fill && fill.Bytes == frame.Size &&
            fill.Operand.IsConstValue(0) && IsFrameAddress(fill.Destination, out int at) && at == start &&
            ReferenceDefinitionDominates(reserved, node)).ToArray();
        Node? clear = clears.FirstOrDefault(candidate => initializers.All(store => ReferenceDefinitionDominates(candidate, store)));
        if (clear == null) return false;
        foreach (var (offset, type) in _frameTypes)
        {
            var layout = _p.Layouts.SizeOf(type);
            if (offset >= end || layout.Known && layout.Size > 0 && (long)offset + layout.Size <= start) continue;
            if (!layout.Known || layout.Size <= 0 || offset < start || (long)offset + layout.Size > end ||
                !RuntimeIndependentStorage(type, unmanaged: true)) return false;
        }
        if (FrameConflicts.Any(offset => offset >= start && offset < end)) return false;
        bool typed = false;
        var protocols = new Dictionary<Node, InvokerProtocol>();
        foreach (Node node in nodes)
        {
            if (node.Op is Op.Load or Op.Store && node.In.Length > 0 && IsFrameAddress(node.In[0], out int memoryAt))
            {
                int width = node.Op == Op.Load ? node.Type.Bytes() : node.In[1].Type.Bytes();
                if (memoryAt < end && (long)memoryAt + width > start &&
                    (memoryAt < start || width <= 0 || (long)memoryAt + width > end || !initializers.Contains(node))) return false;
            }
            for (int input = 0; input < node.In.Length; input++)
            {
                Node address = node.In[input];
                if (!IsFrameAddress(address, out int at) || at >= end) continue;
                if (at < start)
                {
                    // No lower-base escape may hide an alias into the new allocation. A physical
                    // call capture proved unused is not an observer of any part of the frame.
                    if (node.Op is Op.Call or Op.TailCall && InvokerInputReach(node, input, protocols) != StackPromotion.NotTaken ||
                        node.Op == Op.Store && input == 1 || node.Op is Op.Phi or Op.Select or Op.Return) return false;
                    continue;
                }
                if (node.Op is Op.Add or Op.Sub && input == 0 && node.In.Length == 2 && node.In[1].IsConst &&
                    IsFrameAddress(node, out int derived) && derived >= start && derived < end) continue;
                if (node.Op == Op.Store && input == 0 && initializers.Contains(node)) continue;
                if (!ReferenceDefinitionDominates(reserved, node) || !ReferenceEquals(node, clear) &&
                    !ReferenceDefinitionDominates(clear, node)) return false;
                if (node.Op == Op.Store && input == 1 && node.In.Length == 2 && node.In[1].Type == VT.I64 &&
                    ByteBufferLocationType(node.In[0], _ptr, [], 0) is PointerSig pointer &&
                    RuntimeIndependentStorage(pointer.ElementType, unmanaged: true)) { typed = true; continue; }
                if (node.Op == Op.Call && BlockCopies.Of(node, _p.Helpers) is { IsCopy: false } fill &&
                    ReferenceEquals(fill.Destination, address) && fill.Bytes == frame.Size && at == start &&
                    fill.Operand.IsConstValue(0)) continue;
                return false;
            }
        }
        if (!typed) return false;
        _fixedStackInitializers.UnionWith(initializers);
        allocation = reserved;
        return true;
    }

    private bool EmitFixedStackAllocation(Node node)
    {
        if (!_fixedStackAllocations.TryGetValue(node, out IndexedFrameBuffer? buffer)) return false;
        // The explicit native clears and scalar initializers remain at their original points. The
        // proof permits no observation of this storage before its first complete clear.
        var value = new HTypeExpr(HTypeOp.StackAlloc, _byte, new HConst(buffer.Size, _int)) { Type = buffer.Pointer.Type };
        Emit(new HAssign(new HLocal(buffer.Pointer) { Type = buffer.Pointer.Type }, value), node.Addr);
        return true;
    }
}
