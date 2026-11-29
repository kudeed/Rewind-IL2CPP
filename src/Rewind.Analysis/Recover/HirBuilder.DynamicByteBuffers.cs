using System.Numerics;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record DynamicByteBuffer(Node Bytes, HVar Pointer, int UpperExclusive);
    private readonly Dictionary<Node, DynamicByteBuffer> _dynamicByteBuffers = [];
    private readonly HashSet<Node> _dynamicByteClears = [];

    // Pure type queries for native field loads. They do not evaluate a receiver, execute a call, or
    // infer an object's type from a numeric address. A ref to a reference slot is kept distinct from
    // the object reference stored there.
    private TypeSig? ByteBufferValueType(Node value, HashSet<Node> active, int depth)
    {
        if (depth > 24 || !active.Add(value)) return null;
        try
        {
            if (_sem.TryGetValue(value, out Sem? known))
            {
                if (known is SVal scalar) return scalar.Type;
                if (known is SRef reference) return _m.Sigs.ByRef(reference.Type);
            }
            if (value.Op == Op.Load && value.In.Length == 1)
                return ByteBufferLocationType(value.In[0], value.Type.Bytes(), active, depth + 1);
            if (value.Op == Op.Phi && value.In.Length > 0)
            {
                TypeSig? common = null;
                foreach (Node input in value.In)
                {
                    if (input.IsConstValue(0) || ReferenceEquals(input, value)) continue;
                    TypeSig? type = ByteBufferValueType(input, active, depth + 1);
                    if (type == null || common != null && common.Key != type.Key) return null;
                    common = type;
                }
                return common;
            }
            return null;
        }
        finally { active.Remove(value); }
    }

    private TypeSig? ByteBufferLocationType(Node address, int bytes, HashSet<Node> active, int depth)
    {
        if (depth > 24 || bytes <= 0) return null;
        if (StackOffsetOf(address, 0) is int at && FrameObjectAt(at) is int start &&
            !FrameConflicts.Contains(start) && _frameTypes.TryGetValue(start, out TypeSig? frame))
            return FieldType(frame, (long)at - start, true);
        if (!MetadataAddress(address, out Node? basis, out long offset) ||
            ByteBufferValueType(basis!, active, depth + 1) is not { } owner) return null;
        return owner switch
        {
            ByRefSig reference => FieldType(reference.ElementType, offset, true),
            PointerSig pointer => FieldType(pointer.ElementType, offset, true),
            _ when IsReference(owner) => FieldType(owner, offset, false),
            _ => null,
        };

        TypeSig? FieldType(TypeSig type, long displacement, bool storage)
        {
            if (Open(type) || !Nameable(type) || displacement is < 0 or > int.MaxValue) return null;
            if (storage && displacement == 0 && _p.Layouts.SizeOf(type) is { Known: true } whole && whole.Size == bytes) return type;
            if (storage && !IsStructType(type)) return null;
            for (int level = 0; level < 16; level++)
            {
                if (_p.Layouts.FieldAt(type, (int)displacement) is not { } field) return null;
                if (field.Offset == displacement && field.Size == bytes) return field.Type;
                if (!IsStructType(field.Type)) return null;
                displacement -= field.Offset;
                type = field.Type;
            }
            return null;
        }
    }

    private bool ByteBufferArrayLength(Node value) => value.Op == Op.Load && value.In.Length == 1 &&
        value.Type is VT.I32 or VT.I64 && MetadataAddress(value.In[0], out Node? array, out long offset) &&
        offset == _header + _ptr && ByteBufferValueType(array!, [], 0) is SzArraySig;

    private IndexRange ByteBufferCountRange(Node value, int depth = 0)
    {
        IndexRange fallback = NativeIndexRange(value, false, 0);
        if (depth > 16) return fallback;
        if (ByteBufferArrayLength(value)) return new(0, int.MaxValue);
        if (value.Op is Op.ZExt or Op.SExt or Op.Trunc && value.In.Length == 1)
        {
            IndexRange source = ByteBufferCountRange(value.In[0], depth + 1);
            if (!(value.Op == Op.ZExt && source.Low < 0) && InsideIndexRange(source, IndexDomain(value, false))) return source;
        }
        if (value.In.Length != 2 || value.Type != VT.I64) return fallback;
        Node left = value.In[0], right = value.In[1];
        if (value.Op == Op.Mul && left.IsConst) (left, right) = (right, left);
        IndexRange input = ByteBufferCountRange(left, depth + 1), result;
        if (value.Op == Op.Shl && right.IsConst && right.UImm < 64)
        {
            BigInteger factor = BigInteger.One << (int)right.UImm;
            result = new(input.Low * factor, input.High * factor);
        }
        else if (value.Op == Op.Mul && right.IsConst && IrBuilder.SImm(right) >= 0)
        {
            long factor = IrBuilder.SImm(right);
            result = new(input.Low * factor, input.High * factor);
        }
        else return fallback;
        return InsideIndexRange(result, IndexDomain(value, false)) ? result : fallback;
    }

    private Node ByteBufferZeroKey(Node value, int depth = 0)
    {
        if (depth > 16) return value;
        if (value.Op is Op.SExt or Op.ZExt && value.In.Length == 1)
            return ByteBufferZeroKey(value.In[0], depth + 1);
        if (value.Type == VT.I64 && value.In.Length == 2)
        {
            Node input = value.In[0], constant = value.In[1];
            if (value.Op == Op.Mul && input.IsConst) (input, constant) = (constant, input);
            BigInteger factor = value.Op == Op.Shl && constant.IsConst && constant.UImm < 64
                ? BigInteger.One << (int)constant.UImm
                : value.Op == Op.Mul && constant.IsConst ? new BigInteger(IrBuilder.SImm(constant)) : BigInteger.Zero;
            if (factor > 0)
            {
                IndexRange source = ByteBufferCountRange(input, depth + 1);
                if (InsideIndexRange(new(source.Low * factor, source.High * factor), IndexDomain(value, false)))
                    return ByteBufferZeroKey(input, depth + 1);
            }
        }
        return value;
    }

    private bool ByteBufferCountOnPath(Node count, Block at, bool zero, Block? edge = null)
    {
        Node key = ByteBufferZeroKey(count);
        foreach (Block block in _fn.Blocks)
        {
            if (!_cfg.IsReachable(block) || block.Terminator is not { Op: Op.Branch, In.Length: 1 } branch ||
                block.Succs.Count != 2 || ReferenceEquals(block.Succs[0], block.Succs[1]) ||
                branch.In[0] is not { Op: Op.CmpEq or Op.CmpNe, In.Length: 2 } comparison) continue;
            Node tested = comparison.In[0], other = comparison.In[1];
            if (tested.IsConstValue(0)) (tested, other) = (other, tested);
            if (!other.IsConstValue(0) || !ReferenceEquals(ByteBufferZeroKey(tested), key)) continue;
            int way = (comparison.Op == Op.CmpEq) == zero ? 0 : 1;
            Block successor = block.Succs[way];
            if (ReferenceEquals(block, at) && edge != null && ReferenceEquals(successor, edge) ||
                !ReferenceEquals(block, at) && successor.Preds.Count == 1 &&
                ReferenceEquals(successor.Preds[0], block) && _cfg.Dominates(successor, at)) return true;
        }
        return false;
    }

    private bool SameByteBuffer(Node value, Node allocation, Node count, HashSet<Node> active, int depth = 0)
    {
        if (ReferenceEquals(value, allocation)) return true;
        if (depth > 24 || !active.Add(value)) return false;
        try
        {
            if (_refLoads.TryGetValue(value, out Node? original)) return SameByteBuffer(original, allocation, count, active, depth + 1);
            if (value.Op != Op.Phi || value.Block == null || value.In.Length != value.Block.Preds.Count) return false;
            bool any = false;
            for (int i = 0; i < value.In.Length; i++)
            {
                Node input = value.In[i];
                if (ReferenceEquals(input, value)) continue;
                if (input.IsConstValue(0))
                {
                    if (!ByteBufferCountOnPath(count, value.Block.Preds[i], true, value.Block)) return false;
                }
                else
                {
                    if (allocation.Block == null || !_cfg.Dominates(allocation.Block, value.Block.Preds[i]) ||
                        !SameByteBuffer(input, allocation, count, active, depth + 1)) return false;
                    any = true;
                }
            }
            return any;
        }
        finally { active.Remove(value); }
    }

    private bool ByteBufferClearComesFirst(Node allocation, Node clear, Node count)
    {
        if (allocation.Block == null || clear.Block == null) return false;
        int budget = 8192;
        var active = new HashSet<Block>();
        bool Walk(Block block, int start)
        {
            if (!active.Add(block)) return false;
            try
            {
                for (int i = start; i < block.Nodes.Count; i++)
                {
                    if (--budget < 0) return false;
                    Node node = block.Nodes[i];
                    if (node.Dead) continue;
                    if (ReferenceEquals(node, clear)) return true;
                    if (node.Op == Op.Store && node.In.Length == 2 && StackOffsetOf(node.In[0], 0) != null &&
                        SameByteBuffer(node.In[1], allocation, count, [])) continue; // parking an address, no payload access
                    if (node.Op is Op.Load or Op.Store or Op.Call or Op.TailCall or Op.Return or Op.Unreachable or
                        Op.DivS or Op.DivU or Op.RemS or Op.RemU) return false;
                }
                return block.Succs.Count > 0 && block.Succs.All(next => Walk(next, 0));
            }
            finally { active.Remove(block); }
        }
        return Walk(allocation.Block, _position[allocation] + 1);
    }

    private void PlanDynamicByteBuffers()
    {
        if (NoStackBuffers || _ptr != 8 || _m.Image.Arch != CpuArch.Arm64 || _m.Image.Format != ImageFormat.Elf ||
            _fn.TryRegions.Count != 0 || _p.ExceptionInfo(_fn.Address) is { TryBlocks.Count: > 0 }) return;
        Node[] nodes = _fn.Blocks.SelectMany(block => block.Nodes).Where(node => !node.Dead).ToArray();
        int bottom = 0;
        foreach (Node node in nodes) if (StackOffsetOf(node, 0) is int offset) bottom = Math.Min(bottom, offset);
        foreach (FrameObject frame in _l.Frame) bottom = Math.Min(bottom, frame.Offset);
        foreach (Node allocation in nodes)
        {
            if (_genericFrameAddresses.Contains(allocation) || allocation.Op != Op.Sub || allocation.Type != VT.I64 ||
                allocation.In.Length != 2 || allocation.Block == null || StackOffsetOf(allocation.In[0], 0) != bottom ||
                bottom > 0 || (bottom & 15) != 0) continue;
            Node aligned = allocation.In[1];
            if (aligned.Op != Op.And || aligned.Type != VT.I64 || aligned.In.Length != 2) continue;
            Node sum = aligned.In[0], mask = aligned.In[1];
            if (!mask.IsConst && sum.IsConst) (sum, mask) = (mask, sum);
            if (!mask.IsConstValue(-16) || mask.Type != VT.I64 || sum.Op != Op.Add || sum.Type != VT.I64 || sum.In.Length != 2) continue;
            Node count = sum.In[0], padding = sum.In[1];
            if (!padding.IsConst && count.IsConst) (count, padding) = (padding, count);
            if (!padding.IsConstValue(15) || padding.Type != VT.I64 || count.Type != VT.I64) continue;
            IndexRange range = ByteBufferCountRange(count);
            if (range.Low < 0 || range.High <= 0 || range.High > long.MaxValue - 15 ||
                range.Low == 0 && !ByteBufferCountOnPath(count, allocation.Block, false)) continue;
            if (nodes.Any(other => !ReferenceEquals(other, allocation) && other.Op == Op.Sub && other.Type == VT.I64 &&
                other.In.Length == 2 && !other.In[1].IsConst && StackOffsetOf(other.In[0], 0) == bottom)) continue;
            // A real pointer field with independently unmanaged element layout anchors the raw buffer's
            // use. An arbitrary byte capacity cannot manufacture a managed object/reference array.
            bool typed = nodes.Any(store => store.Op == Op.Store && store.In.Length == 2 && store.In[1].Type == VT.I64 &&
                SameByteBuffer(store.In[1], allocation, count, []) &&
                ByteBufferLocationType(store.In[0], _ptr, [], 0) is PointerSig pointer &&
                RuntimeIndependentStorage(pointer.ElementType, unmanaged: true));
            if (!typed) continue;
            Node? clear = nodes.FirstOrDefault(call => call.Op == Op.Call &&
                BlockCopies.Of(call, _p.Helpers) is { IsCopy: false } fill && fill.Operand.IsConstValue(0) &&
                ReferenceEquals(fill.Size, count) && SameByteBuffer(fill.Destination, allocation, count, []) &&
                ByteBufferClearComesFirst(allocation, call, count));
            if (clear == null) continue;
            TypeSig pointerType = _m.Sigs.Pointer(_byte);
            HVar variable = _h.NewLocal(pointerType, "buffer");
            _dynamicByteBuffers[allocation] = new(count, variable, bottom);
            _dynamicByteClears.Add(clear);
            _genericFrameAddresses.Add(allocation);
            _sem[allocation] = new SVal(new HLocal(variable) { Type = pointerType });
            _materialize.Add(count); // the same native byte count is used by allocation and later consumers
        }
    }

    private bool EmitDynamicByteBuffer(Node node)
    {
        if (!_dynamicByteBuffers.TryGetValue(node, out DynamicByteBuffer? buffer)) return false;
        // Keep the real allocation point, but expose only the logical payload that the native first
        // clear initializes. Native stack-alignment padding is not a proved zeroed part of this buffer.
        // localsinit supplies the same logical zeroing, with no intervening observable operation.
        var allocation = new HTypeExpr(HTypeOp.StackAlloc, _byte, IntValue(buffer.Bytes)) { Type = buffer.Pointer.Type };
        Emit(new HAssign(new HLocal(buffer.Pointer) { Type = buffer.Pointer.Type }, allocation), node.Addr);
        return true;
    }
}
