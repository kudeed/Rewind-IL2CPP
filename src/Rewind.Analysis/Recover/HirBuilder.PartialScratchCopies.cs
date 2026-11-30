using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly HashSet<(int Start, int Size)> _partialScratchBuffers = [];

    // A raw temporary can hold a struct tail, including alignment gaps. Only
    // complete public numerical/bool fields may cross into managed storage.
    private FieldSlot[]? PartialScratchFields(TypeSig type, int offset, int size)
    {
        TypeLayout layout = _p.Layouts.Of(type);
        if (!layout.Known || offset < 0 || size <= 0 || (long)offset + size > layout.Size) return null;
        var fields = layout.Fields.Where(f => f.Offset < (long)offset + size && (long)f.Offset + f.Size > offset)
            .OrderBy(f => f.Offset).ToArray();
        long end = offset;
        foreach (FieldSlot field in fields)
        {
            if (field.Offset < end || field.Size <= 0 || (long)field.Offset + field.Size > (long)offset + size ||
                field.Field.IsStatic || (field.Field.Attrs & FieldDef.AccessMask) != 6 ||
                (field.Field.Attrs & FieldDef.InitOnly) != 0 ||
                !(field.Type is PrimitiveSig { Element: Il2CppTypeEnum.Boolean } || ExactNumericalValue(field.Type, []))) return null;
            end = (long)field.Offset + field.Size;
        }
        return fields.Length > 1 ? fields : null;
    }

    // Match the existing typed-copy boundary: typed ref consumers keep their
    // declared value semantics, but explicit byte observations of padding do not.
    private bool PartialPaddingUnobserved(int ownerStart, TypeSig owner, int offset, int size)
    {
        var padding = Enumerable.Range(offset, size).Where(i => IsPadding(owner, i, 1))
            .Select(i => (long)ownerStart + i).ToList();
        if (padding.Count == 0) return true;
        if (!PartialPaddingNotCopied(ownerStart, owner, offset, size)) return false;
        bool TypedOwnerCall(Node call, int input, int at)
        {
            if (at != ownerStart || call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info || input >= info.Slots.Count) return false;
            var target = _p.Resolve(info.Target);
            if (!target.IsManaged) return false;
            int position = _p.Abi.Regs.IntPositionOfSlot(info.Slots[input]);
            if (position < 0) return false;
            bool any = false;
            bool Match(MethodAbi abi)
            {
                any = true;
                return abi.Params.Any(p => p.Position == position && p.Type is ByRefSig reference && reference.ElementType.Key == owner.Key);
            }
            foreach (MethodDef method in target.Methods) if (!Match(_p.Abi.For(method, [], []))) return false;
            foreach (MethodInst instance in target.Insts) if (!Match(_p.Abi.For(instance))) return false;
            return any;
        }
        Node[] observed = _fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).ToArray();
        var disjointReads = MixedScratchDisjointLoadInputs(observed, new Cfg(_fn), ownerStart + offset, size);
        foreach (Node node in observed)
        {
            if (node.Op == Op.Load)
            {
                if (IsFrameAddress(node.In[0], out int at) && padding.Any(p => p >= at && p < (long)at + node.Type.Bytes())) return false;
                if (RawStackAnchor(node.In[0], 0) is { Indexed: true } && !disjointReads.Contains((node, 0))) return false;
            }
            if (node.Op == Op.Store && IsFrameAddress(node.In[1], out int stored) && stored >= ownerStart && stored <= padding[^1]) return false;
            if (node.Op is not (Op.Call or Op.TailCall) || BlockCopies.Of(node, _p.Helpers, tail: true) != null) continue;
            for (int input = 0; input < node.In.Length; input++)
            {
                if (!IsFrameAddress(node.In[input], out int at) || at > padding[^1]) continue;
                if (KnownStackCallAvoidsPadding(node, input, at, padding) || TypedOwnerCall(node, input, at)) continue;
                return false;
            }
        }
        return true;
    }

    private void PlanPartialScratchBuffers()
    {
        if (NoStackBuffers) return;
        bool FrameDependent(Node value, HashSet<Node> seen)
        {
            if (!seen.Add(value) || value.Op is Op.Load or Op.Call or Op.Proj) return false;
            if (_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp) && ReferenceEquals(value, sp)) return true;
            return value.In.Any(input => FrameDependent(input, seen));
        }
        var cfg = new Cfg(_fn);
        var nodes = _fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).ToArray();
        foreach (Node call in nodes)
        {
            if (call.Block == null || BlockCopies.Of(call, _p.Helpers, tail: true) is not { IsCopy: true, Bytes: >= 8 and <= 65536 } copy ||
                !IsFrameAddress(copy.Operand, out int start) || !IsFrameAddress(copy.Destination, out int target) ||
                FrameObjectAt(target) is not int ownerStart || !_frameTypes.TryGetValue(ownerStart, out TypeSig? owner) ||
                PartialScratchFields(owner, target - ownerStart, copy.Bytes) == null ||
                !PartialPaddingUnobserved(ownerStart, owner, target - ownerStart, copy.Bytes)) continue;
            int size = copy.Bytes; long end = (long)start + size;
            if ((long)target < end && start < (long)target + size ||
                _stackBuffers.Any(p => p.Key < end && start < (long)p.Key + p.Value.Size) ||
                _fakeBoxes.Any(p => p.Key < end && start < (long)p.Key + _header + Math.Max(1, _p.Layouts.SizeOf(p.Value).Size))) continue;
            bool safe = true;
            foreach (var (at, type) in _frameTypes)
            {
                var extent = _p.Layouts.SizeOf(type);
                if (!extent.Known) { safe = false; break; }
                if (at >= end || (long)at + extent.Size <= start) continue;
                if (at < start || (long)at + extent.Size > end || type is not PrimitiveSig || IsReference(type)) { safe = false; break; }
            }
            if (!safe) continue;
            var initialized = new bool[size];
            var disjointLoadInputs = MixedScratchDisjointLoadInputs(nodes, cfg, start, size);
            foreach (Node node in nodes)
            {
                if (ReferenceEquals(node, call)) continue;
                if (node.Op is Op.Load or Op.Store && IsFrameAddress(node.In[0], out int memory))
                {
                    int width = node.Op == Op.Load ? node.Type.Bytes() : node.In[1].Type.Bytes();
                    if (memory < end && start < (long)memory + width)
                    {
                        if (node.Op != Op.Store || width is not (1 or 2 or 4 or 8) || memory < start ||
                            (long)memory + width > end || FrameDependent(node.In[1], [])) { safe = false; break; }
                        bool before = node.Block != null && (ReferenceEquals(node.Block, call.Block)
                            ? node.Block.Nodes.IndexOf(node) < node.Block.Nodes.IndexOf(call)
                            : cfg.Dominates(node.Block, call.Block));
                        if (before) for (int i = memory - start; i < memory - start + width; i++) initialized[i] = true;
                        continue;
                    }
                }
                for (int input = 0; input < node.In.Length; input++)
                {
                    if (!IsFrameAddress(node.In[input], out int at))
                    {
                        if (FrameDependent(node.In[input], []) && !disjointLoadInputs.Contains((node, input)))
                        { safe = false; break; }
                        continue;
                    }
                    if (node.Op is Op.Call or Op.TailCall && at < start)
                    {
                        if (BlockCopies.Of(node, _p.Helpers, tail: true) is { Bytes: > 0 } bounded &&
                            (input == bounded.DestinationInput || bounded.IsCopy && input == bounded.OperandInput) &&
                            (long)at + bounded.Bytes <= start) continue;
                        if (KnownStackCallEndsBefore(node, input, at, start)) continue;
                        safe = false; break;
                    }
                    if (at < start || at >= end) continue;
                    if (node.Op is Op.Add or Op.Sub && IsFrameAddress(node, out int derived) && derived >= start && derived < end) continue;
                    // Retained pointers, unknown calls and alternate copies can
                    // observe another interpretation of the same bytes.
                    safe = false; break;
                }
                if (!safe) break;
            }
            if (!safe || !initialized.All(v => v)) continue;
            _stackBuffers[start] = (size, _h.NewLocal(_m.Sigs.Pointer(_byte), "buffer"));
            _partialScratchBuffers.Add((start, size));
        }
    }

    private bool TryEmitPartialScratchCopy(Node destination, Node source, int size, ulong address)
    {
        if (!IsFrameAddress(source, out int start) || !_partialScratchBuffers.Contains((start, size)) ||
            BufferAddress(start) is not { } buffer || RunOf(BlockPlace(destination, size, null)) is not { } run ||
            !StablePartialCopyOwner(run.Owner, true) || PartialScratchFields(run.Type, run.Offset, size) is not { } fields) return false;
        foreach (FieldSlot field in fields)
        {
            int offset = field.Offset - run.Offset;
            HExpr at = offset == 0 ? buffer : new HBinary(HBinaryOp.Add, buffer, new HConst(offset, _int)) { Type = buffer.Type };
            var pointer = new HConv(HConvKind.U, at) { Type = _m.Sigs.Pointer(field.Type) };
            var value = new HDeref(pointer) { Type = field.Type };
            var member = new HField { Object = run.Owner, Field = field.Field, DeclaringType = run.Type, Type = field.Type };
            Emit(new HAssign(member, value), address);
        }
        return true;
    }
}
