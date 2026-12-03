using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    public static Action<int, ulong, string>? FragmentRejectionTrace;
    // A wide native word can cross a raw byte local and an already typed
    // nullable. Resolve each original occupied source byte at its own address;
    // never create a competing long which the later byte reads cannot see.
    private bool TryEmitFragmentedFrameStore(Node store)
    {
        if (TryEmitSplitPointerFrameStore(store)) return true;
        Node input = store.In[1];
        if (input.Type != VT.I64 || !IsFrameAddress(store.In[0], out int start)) return false;
        Sem source = Eval(input);
        List<Part>? fields = source switch
        {
            SBitFragments { Captured: true } fragments => fragments.Parts,
            SParts parts when input.Op == Op.Load && _materialize.Contains(input) => parts.Parts,
            SPair pair => [new Part(0, 4, pair.Low), new Part(4, 4, pair.High)],
            _ => null
        };
        if (source is SChunk { Size: 8 } chunk)
        {
            fields = [];
            var snapshot = new HLocal(chunk.Snapshot) { Type = chunk.Type };
            if (!Leaves(snapshot, chunk.Type, chunk.Offset, chunk.Size, 0, fields)) return false;
        }
        if (fields == null || fields.Count < 2 || fields.Any(p => p.Offset < 0 || p.Size <= 0 || p.Offset + p.Size > 8 ||
            p.Value.Type == null || IsReference(p.Value.Type) || p.Value.Type is PointerSig or ByRefSig || IsStructType(p.Value.Type))) return false;
        var ordered = fields.OrderBy(p => p.Offset).ToArray();
        for (int i = 1; i < ordered.Length; i++)
            if (ordered[i].Offset < ordered[i - 1].Offset + ordered[i - 1].Size) return false;
        var holes = Enumerable.Range(0, 8).Where(i => !fields.Any(p => i >= p.Offset && i < p.Offset + p.Size))
            .Select(i => (long)start + i).ToList();
        if (holes.Count == 0) return false; // ordinary complete pairs retain their existing route
        bool crossing = _frameTypes.Any(p => _p.Layouts.SizeOf(p.Value) is { Known: true, Size: > 0 } e &&
            p.Key < (long)start + 8 && (long)p.Key + e.Size > start &&
            (p.Key > start || (long)p.Key + e.Size < (long)start + 8));
        if (!crossing) return false;
        bool Reject(string reason) { Problem("fragmented frame store rejected: " + reason); return true; }
        if (!FragmentHolesUnobserved(holes)) return Reject("original padding observation remains possible");
        var writes = new List<(HExpr Target, HExpr Value)>();
        foreach (Part field in fields)
        {
            Place place = FramePlace(start + field.Offset, field.Size);
            if (place is not PLocation target || _p.Layouts.SizeOf(target.Type) is not { Known: true, Size: var width } ||
                width != field.Size || IsReference(target.Type) || target.Type is PointerSig or ByRefSig || IsStructType(target.Type)) return Reject("destination scalar view does not match original fragment width");
            HExpr value = target.Type.Key == field.Value.Type!.Key ? field.Value :
                ValueFromBits(BitsOfValue(field.Value, field.Size), target.Type, field.Size);
            writes.Add((target.Location, value));
        }
        // Captured source locals / SChunk snapshots predate every target write.
        foreach (var write in writes) Emit(new HAssign(write.Target, write.Value), store.Addr);
        return true;
    }

    // The original SP is the provenance boundary. Select/Phi/arithmetical
    // transformations do not erase that provenance. Raw pointer-width loads
    // and call results used as addresses are unknown, never a no-frame proof.
    // For stored data, unknown numeric bits alone are not an address escape;
    // every actual store of SP-derived data is separately rejected below,
    // including the first spill before any reload can hide its provenance.
    private bool FragmentMayAddressFrame(Node value, bool rejectUnknownAddress)
    {
        var pending = new Stack<Node>();
        var seen = new HashSet<Node>();
        var anchors = new HashSet<Node>();
        var predecessors = new Dictionary<Node, List<Node>>();
        pending.Push(value);
        while (pending.TryPop(out Node? node))
        {
            if (!seen.Add(node)) continue;
            if (seen.Count > 2048) return true;
            if (_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp) && ReferenceEquals(node, sp)) return true;
            if (FragmentKnownManagedReturn(node)) { anchors.Add(node); continue; }
            if (FragmentKnownVirtualDescriptor(node)) { anchors.Add(node); continue; }
            if (!rejectUnknownAddress && (FragmentKnownScalarReturn(node) || OriginalFloatingReturn(node))) { anchors.Add(node); continue; }
            if (_sem.TryGetValue(node, out Sem? known))
            {
                if (known is SFrame) return true;
                if (FragmentKnownNonFrameRoot(known)) { anchors.Add(node); continue; }
            }
            if (node.Op == Op.Undef && rejectUnknownAddress) return true;
            if (node.Op == Op.Param)
            {
                if (rejectUnknownAddress && node.Type == VT.I64 && !_fn.Params.Values.Contains(node)) return true;
                anchors.Add(node);
                continue;
            }
            // SlotValue is an immutable original metadata descriptor, never a
            // pointer to this invocation's private negative-offset frame.
            if (node.Op is Op.Const or Op.SlotValue or Op.Undef) { anchors.Add(node); continue; }
            if (rejectUnknownAddress && node.Type == VT.I64 && node.In.Length == 0) return true;
            if (node.Op == Op.Load)
            {
                if (rejectUnknownAddress && node.Type == VT.I64) return true;
                anchors.Add(node);
                continue; // A scalar load's address is not the loaded scalar.
            }
            if (node.Op is Op.Call or Op.TailCall or Op.Proj && rejectUnknownAddress && node.Type == VT.I64) return true;
            IEnumerable<Node> dependencies = node.In;
            if (rejectUnknownAddress)
            {
                // Select's condition and a constant address displacement are
                // not original address seeds. A closed phi+offset cycle cannot
                // acquire a fake anchor from either of those scalar values.
                if (node.Op == Op.Select && node.In.Length == 3) dependencies = node.In.Skip(1);
                else if (node.Op is Op.Add or Op.Sub && node.In.Length == 2 && node.In[1].IsConst && !node.In[0].IsConst)
                    dependencies = [node.In[0]];
                else if (node.Op == Op.Add && node.In.Length == 2 && node.In[0].IsConst && !node.In[1].IsConst)
                    dependencies = [node.In[1]];
            }
            foreach (Node input in dependencies)
            {
                if (!predecessors.TryGetValue(input, out List<Node>? readers)) predecessors.Add(input, readers = []);
                readers.Add(node);
                pending.Push(input);
            }
        }
        if (!rejectUnknownAddress) return false;
        // Every reachable SCC needs a real external address origin. Merely
        // exhausting a visited set on an unseeded phi cycle proves nothing.
        var anchored = new HashSet<Node>(anchors);
        var ready = new Queue<Node>(anchors);
        while (ready.TryDequeue(out Node? seed))
            if (predecessors.TryGetValue(seed, out List<Node>? readers))
                foreach (Node reader in readers)
                    if (anchored.Add(reader)) ready.Enqueue(reader);
        return seen.Any(node => !anchored.Contains(node));
    }

    private bool FragmentHolesUnobserved(List<long> holes)
    {
        bool Reject(string reason, Node? node = null)
        {
            FragmentRejectionTrace?.Invoke(_method.Index, node?.Addr ?? 0,
                $"holes={string.Join(",", holes)} {reason} node={node?.Id}");
            return false;
        }
        if (holes.Count == 0) return true;
        // Only callee-owned storage below its original entry SP is disjoint
        // from incoming pointer arguments. Positive argument/home slots can
        // alias caller-owned objects and require a different certificate.
        if (holes.Any(p => p >= 0)) return Reject("caller-owned");
        foreach (Node node in _fn.Blocks.SelectMany(b => b.Nodes).Where(n => !n.Dead))
        {
            if (node.Op == Op.Load)
            {
                if (IsFrameAddress(node.In[0], out int at))
                {
                    int width = node.Type.Bytes();
                    if (width <= 0 || holes.Any(p => p >= at && p < (long)at + width)) return Reject($"frame-read at={at} size={width}", node);
                }
                else if (FragmentMayAddressFrame(node.In[0], rejectUnknownAddress: true)) return Reject("unknown-load-address", node);
            }
            // A stack address written anywhere can later be reloaded through an
            // alias. Refuse before dropping any unknown source bytes; a spill
            // location being disjoint from the holes does not prove its data safe.
            if (node.Op == Op.Store && FragmentMayAddressFrame(node.In[1], rejectUnknownAddress: false)) return Reject("stored-frame-address", node);
            if (node.Op == Op.Return && node.In.Any(input => FragmentMayAddressFrame(input, rejectUnknownAddress: false))) return Reject("returned-frame-address", node);
            if (node.Op is not (Op.Call or Op.TailCall)) continue;
            if (Rewind.Analysis.Passes.BlockCopies.Of(node, _p.Helpers, tail: true) is { } block)
            {
                if (block.IsCopy)
                {
                    if (IsFrameAddress(block.Operand, out int read))
                    {
                        if (block.Bytes <= 0 || holes.Any(p => p >= read && p < (long)read + block.Bytes)) return Reject($"copy-read at={read} size={block.Bytes}", node);
                    }
                    else if (FragmentMayAddressFrame(block.Operand, rejectUnknownAddress: true)) return Reject("unknown-copy-source", node);
                }
                continue;
            }
            // A proven original vtable signature consumes only its ABI inputs.
            // Extra captured volatile registers/outgoing slots are not arguments;
            // preserve the real target, receiver, MethodInfo and every real input.
            var virtualAbi = FragmentOriginalVirtualAbi(node);
            var virtualSlots = virtualAbi == null ? null : ProgramAnalysis.SlotsFrom(virtualAbi, _fn.Regs).Slots;
            for (int i = 0; i < node.In.Length; i++)
            {
                if (virtualSlots != null && node.Aux is CallInfo virtualInfo &&
                    virtualInfo.Slots[i].Kind != ArgSlotKind.Target && !virtualSlots.Contains(virtualInfo.Slots[i])) continue;
                if (!IsFrameAddress(node.In[i], out int at))
                {
                    if (FragmentMayAddressFrame(node.In[i], rejectUnknownAddress: !(FragmentScalarCallInput(node, i) || OriginalFloatingCallInput(node, i))))
                        return Reject($"unknown-call-input={i} value={node.In[i].Id}", node);
                    continue;
                }
                if (KnownStackCallAvoidsPadding(node, i, at, holes)) continue;
                if (NullableVectorPayloadFootprint(node, i) && !holes.Any(p => p == at || p >= (long)at + 4 && p < (long)at + 16)) continue;
                return Reject($"frame-call-input={i} at={at}", node);
            }
        }
        return true;
    }

    // Exact original native footprint: hasValue byte, then three FP words at
    // +4/+8/+12. The false branch clears x0 before a no-argument managed throw;
    // it does not forward the nullable address. No padding byte is loaded.
    private bool NullableVectorPayloadFootprint(Node call, int input)
    {
        if (call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info || input >= info.Slots.Count ||
            info.Slots[input].Kind != ArgSlotKind.IntReg || info.Slots[input].Index != 0 ||
            _m.Image.Arch != Rewind.Binary.CpuArch.Arm64 || _p.RangeOf(info.Target) is not { } range || range.Start != info.Target || range.End - range.Start != 40) return false;
        uint[] expected = [0xa9bf4ffe, 0x39400008, 0xaa0003f3, 0x35000068, 0xaa1f03e0,
            0, 0x2d408660, 0xbd400e62, 0xa8c14ffe, 0xd65f03c0];
        for (int i = 0; i < expected.Length; i++)
            if (i != 5 && _m.Image.U32(range.Start + (ulong)i * 4) != expected[i]) return false;
        var transfer = A64Decoder.Decode(_m.Image.U32(range.Start + 20), range.Start + 20);
        if (transfer.Op != A64Op.Bl) return false;
        var target = _p.Resolve(transfer.Target);
        // A known managed zero-argument static service has no route to the
        // original stack address; unknown native/indirect targets are rejected.
        return target.Methods.Count != 0 && target.Insts.Count == 0 &&
            target.Methods.All(m => m.IsStatic && m.Parameters.Length == 0 && m.ReturnType.IsVoid);
    }
}
