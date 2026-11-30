using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A native partial-structure snapshot need not acquire the structure's
    // managed layout. If its only observations are exact whole-region byte
    // copies, retain the original bytes in a stack buffer of that exact size.
    private void PlanCopyScratchBuffers()
    {
        if (NoStackBuffers) return;
        var nodes = _fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).ToArray();
        var candidates = new HashSet<(int Start, int Size)>();
        foreach (Node node in nodes)
            if (BlockCopies.Of(node, _p.Helpers, tail: true) is { IsCopy: true, Bytes: >= 8 and <= 65536 } copy &&
                IsFrameAddress(copy.Destination, out int start)) candidates.Add((start, copy.Bytes));
        foreach (var (start, size) in candidates.OrderByDescending(c => c.Size))
        {
            long end = (long)start + size;
            if (_stackBuffers.Any(p => p.Key < end && start < (long)p.Key + p.Value.Size) ||
                _fakeBoxes.Any(p => p.Key < end && start < (long)p.Key + _header + Math.Max(1, _p.Layouts.SizeOf(p.Value).Size))) continue;
            // A typed managed owner must stay on the field-wise copy path.
            bool safe = true, copiedIn = false, copiedOut = false;
            foreach (var (at, type) in _frameTypes)
            {
                var layout = _p.Layouts.SizeOf(type);
                if (!layout.Known) { safe = false; break; }
                if (at >= end || (long)at + layout.Size <= start) continue;
                if (at < start || (long)at + layout.Size > end || type is not PrimitiveSig || IsReference(type))
                { safe = false; break; }
            }
            if (!safe) continue;
            foreach (Node node in nodes)
            {
                // Zero initialization is a byte write, not a typed observation.
                // Keep it in the emitted buffer; require its entire width inside
                // the original scratch extent, and never accept pointer stores.
                if (node.Op == Op.Store && node.In.Length == 2 && node.In[1].IsConstValue(0) &&
                    node.In[1].Type.Bytes() is 1 or 2 or 4 or 8 &&
                    IsFrameAddress(node.In[0], out int zeroAt) && zeroAt >= start &&
                    (long)zeroAt + node.In[1].Type.Bytes() <= end) continue;
                if (node.Op is Op.Load or Op.Store && IsFrameAddress(node.In[0], out int memory))
                {
                    int width = node.Op == Op.Load ? node.Type.Bytes() : node.In[1].Type.Bytes();
                    if (memory < end && start < (long)memory + width) { safe = false; break; }
                }
                if (node.Op is Op.Call or Op.TailCall)
                    for (int input = 0; input < node.In.Length; input++)
                    {
                        if (!IsFrameAddress(node.In[input], out int handed) || handed >= start) continue;
                        if (BlockCopies.Of(node, _p.Helpers, tail: true) is { Bytes: > 0 } bounded &&
                            (input == bounded.DestinationInput || bounded.IsCopy && input == bounded.OperandInput) &&
                            (long)handed + bounded.Bytes <= start) continue;
                        if (KnownStackCallEndsBefore(node, input, handed, start)) continue;
                        // An unknown callee receiving an earlier frame address
                        // has no proven bound separating it from this scratch.
                        safe = false;
                        break;
                    }
                if (!safe) break;
                for (int i = 0; i < node.In.Length; i++)
                {
                    if (!IsFrameAddress(node.In[i], out int at) || at < start || at >= end) continue;
                    // Derived constant addresses must remain within the region;
                    // their complete downstream uses are examined in this scan.
                    if (node.Op is Op.Add or Op.Sub && IsFrameAddress(node, out int derived) &&
                        derived >= start && derived < end) continue;
                    if (BlockCopies.Of(node, _p.Helpers, tail: true) is { IsCopy: true } copy &&
                        copy.Bytes == size && at == start)
                    {
                        if (i == copy.DestinationInput) { copiedIn = true; continue; }
                        if (i == copy.OperandInput) { copiedOut = true; continue; }
                    }
                    // Direct scalar access, typed calls, pointer stores, phi
                    // escapes and differently sized copies forbid this route.
                    safe = false;
                    break;
                }
                if (!safe) break;
            }
            if (!safe || !copiedIn || !copiedOut) continue;
            TypeSig pointer = _m.Sigs.Pointer(_byte);
            _stackBuffers[start] = (size, _h.NewLocal(pointer, "buffer"));
        }
        PlanZeroCopyScratchBuffers();
    }
    // Use the same declared memory extents as stack promotion. An unrelated
    // earlier local passed by reference does not expose all higher frame bytes.
    // Raw pointers, unknown/shared alternatives and partial overlaps still fail.
    private int? TypedStackParameterExtent(AbiParam parameter)
    {
        TypeSig? type = parameter.Type;
        if (type is ByRefSig reference) type = reference.ElementType;
        else if (parameter.Role != ParamRole.ReturnBuffer && parameter.Pass != PassKind.Indirect &&
                 !(parameter.Role == ParamRole.This && type?.Definition is { IsValueType: true })) return null;
        if (type == null || Open(type)) return null;
        return _p.Layouts.SizeOf(type) is { Known: true, Size: > 0 } layout ? layout.Size : null;
    }

    private bool KnownStackCallEndsBefore(Node call, int input, int at, int boundary)
    {
        if (call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info || input >= info.Slots.Count) return false;
        ArgSlot slot = info.Slots[input];
        var target = _p.Resolve(info.Target);
        if (target.Helper != null)
            return _p.ShapeOf(info.Target)?.Slots is { } used && !used.Contains(slot);
        if (!target.IsManaged) return false;
        int position = _p.Abi.Regs.IntPositionOfSlot(slot);
        if (position < 0) return false;
        bool any = false;
        bool Safe(MethodAbi abi)
        {
            any = true;
            foreach (AbiParam parameter in abi.Params)
            {
                if (parameter.Pass is PassKind.Float or PassKind.FloatAggregate && !_p.Abi.Regs.SharedPositions) continue;
                if (position < parameter.Position || position >= parameter.Position + parameter.Count) continue;
                if (position != parameter.Position || TypedStackParameterExtent(parameter) is not int extent ||
                    (long)at + extent > boundary) return false;
            }
            return true;
        }
        foreach (MethodDef method in target.Methods)
            if (!Safe(_p.Abi.For(method, [], []))) return false;
        foreach (MethodInst instance in target.Insts)
            if (!Safe(_p.Abi.For(instance))) return false;
        return any;
    }

}
