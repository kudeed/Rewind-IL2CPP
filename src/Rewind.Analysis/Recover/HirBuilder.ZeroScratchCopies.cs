using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly HashSet<(int Start, int Size)> _zeroCopyScratchBuffers = [];

    // A zero-only native temporary is real byte storage, not a guessed struct.
    // Keep every original zero write/fill in an exact-sized buffer. Its sole
    // observation is this original block copy; no typed view or escaped pointer
    // may observe bytes that a field projection would cease to represent.
    private void PlanZeroCopyScratchBuffers()
    {
        if (NoStackBuffers || _ptr != 8) return;
        Node[] nodes = _fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).ToArray();
        var cfg = new Cfg(_fn);
        bool FrameDependent(Node node, HashSet<Node> seen)
        {
            if (!seen.Add(node) || node.Op is Op.Load or Op.Call or Op.Proj) return false;
            if (_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp) && ReferenceEquals(node, sp)) return true;
            return node.In.Any(input => FrameDependent(input, seen));
        }
        bool ResultUnused(Node call) => !nodes.Any(n => n.In.Any(input => ReferenceEquals(input, call)));
        foreach (Node current in nodes)
        {
            if (current.Block == null || BlockCopies.Of(current, _p.Helpers, tail: true) is not { IsCopy: true, Bytes: >= 8 and <= 65536 } copy ||
                !IsFrameAddress(copy.Operand, out int start) || !ResultUnused(current)) continue;
            int size = copy.Bytes; long end = (long)start + size;
            if (end > int.MaxValue || _stackBuffers.Any(p => p.Key < end && start < (long)p.Key + p.Value.Size) ||
                _fakeBoxes.Any(p => p.Key < end && start < (long)p.Key + _header + Math.Max(1, _p.Layouts.SizeOf(p.Value).Size)) ||
                _rawCells.Any(p => p.Key < end && start < (long)p.Key + p.Value)) continue;
            if (IsFrameAddress(copy.Destination, out int target) && target < end && start < (long)target + size) continue;
            bool safe = true;
            foreach (var views in new[] { _frameTypes, RefinedFrameTypes })
                foreach (var (at, type) in views)
                {
                    var extent = _p.Layouts.SizeOf(type);
                    if (!extent.Known || extent.Size <= 0) { safe = false; break; }
                    if (at >= end || (long)at + extent.Size <= start) continue;
                    if (at < start || (long)at + extent.Size > end || type is not PrimitiveSig || IsReference(type))
                    { safe = false; break; }
                }
            if (!safe) continue;
            var initialized = new bool[size];
            var disjointLoadInputs = MixedScratchDisjointLoadInputs(nodes, cfg, start, size);
            bool Overlap(int at, int bytes) => bytes > 0 && at < end && start < (long)at + bytes;
            void Written(Node node, int at, int bytes)
            {
                bool dominates = node.Block != null && (ReferenceEquals(node.Block, current.Block)
                    ? node.Block.Nodes.IndexOf(node) < node.Block.Nodes.IndexOf(current)
                    : _fn.TryRegions.Count == 0 && cfg.Dominates(node.Block, current.Block));
                if (!dominates) return;
                for (int i = at - start; i < at - start + bytes; i++) initialized[i] = true;
            }
            foreach (Node node in nodes)
            {
                if (ReferenceEquals(node, current)) continue;
                if (node.Op is Op.Load or Op.Store)
                {
                    if (node.In.Length != (node.Op == Op.Load ? 1 : 2)) { safe = false; break; }
                    if (!IsFrameAddress(node.In[0], out int at))
                    {
                        if (FrameDependent(node.In[0], []) &&
                            !(node.Op == Op.Load && disjointLoadInputs.Contains((node, 0)))) { safe = false; break; }
                    }
                    else
                    {
                        int width = node.Op == Op.Load ? node.Type.Bytes() : node.In[1].Type.Bytes();
                        if (Overlap(at, width))
                        {
                            if (node.Op != Op.Store || width is not (1 or 2 or 4 or 8) || at < start ||
                                (long)at + width > end || !node.In[1].IsConstValue(0)) { safe = false; break; }
                            Written(node, at, width); continue;
                        }
                    }
                    if (node.Op == Op.Store && FrameDependent(node.In[1], [])) { safe = false; break; }
                }
                var memory = BlockCopies.Of(node, _p.Helpers, tail: true);
                for (int input = 0; input < node.In.Length; input++)
                {
                    if (!IsFrameAddress(node.In[input], out int at))
                    {
                        if (FrameDependent(node.In[input], []) && !disjointLoadInputs.Contains((node, input)))
                        { safe = false; break; }
                        continue;
                    }
                    if (node.Op is Op.Call or Op.TailCall)
                    {
                        if (memory is { Bytes: > 0 } bounded &&
                            (input == bounded.DestinationInput || bounded.IsCopy && input == bounded.OperandInput))
                        {
                            if (!Overlap(at, bounded.Bytes)) continue;
                            if (bounded.IsCopy || input != bounded.DestinationInput || !bounded.Operand.IsConstValue(0) ||
                                at < start || (long)at + bounded.Bytes > end || !ResultUnused(node)) { safe = false; break; }
                            Written(node, at, bounded.Bytes); continue;
                        }
                        if (at >= end || at < start && KnownStackCallEndsBefore(node, input, at, start)) continue;
                        safe = false; break;
                    }
                    if (at < start || at >= end) continue;
                    if (node.Op is Op.Add or Op.Sub && IsFrameAddress(node, out int derived) && derived >= start && derived < end) continue;
                    safe = false; break;
                }
                if (!safe) break;
            }
            if (!safe || !initialized.All(value => value)) continue;
            _stackBuffers[start] = (size, _h.NewLocal(_m.Sigs.Pointer(_byte), "buffer"));
            _zeroCopyScratchBuffers.Add((start, size));
        }
    }

    // Field projection evaluates its owner once per assignment. An index that
    // reads mutable storage could change after the first zero field write,
    // unlike the original memcpy which evaluated its destination only once.
    // Keep only immutable scalar values and arithmetic; address-taken locals
    // are storage too and cannot borrow this certificate.
    private bool ZeroScratchStableIndex(HExpr index, int depth = 0)
    {
        if (depth > 24 || index.Type is not PrimitiveSig scalar || scalar.Element is not (
            Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
            Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
            Il2CppTypeEnum.I or Il2CppTypeEnum.U)) return false;
        return index switch
        {
            HConst or HArg => true,
            HLocal local => !local.Variable.AddressTaken && !_frameVars.Values.Contains(local.Variable),
            HUnary unary => ZeroScratchStableIndex(unary.Operand, depth + 1),
            HBinary binary => ZeroScratchStableIndex(binary.Left, depth + 1) && ZeroScratchStableIndex(binary.Right, depth + 1),
            HCompare compare => ZeroScratchStableIndex(compare.Left, depth + 1) && ZeroScratchStableIndex(compare.Right, depth + 1),
            HConv convert => ZeroScratchStableIndex(convert.Operand, depth + 1),
            HSelect select => ZeroScratchStableIndex(select.Condition, depth + 1) &&
                ZeroScratchStableIndex(select.WhenTrue, depth + 1) && ZeroScratchStableIndex(select.WhenFalse, depth + 1),
            _ => false
        };
    }

    private bool ZeroScratchStableOwner(HExpr owner, int depth = 0)
    {
        if (depth > 8) return false;
        return owner switch
        {
            HArg or HLocal => true,
            HElement { Array: HArg or HLocal, Index: var index } => ZeroScratchStableIndex(index),
            HField { Object: { } receiver } => ZeroScratchStableOwner(receiver, depth + 1),
            _ => false
        };
    }

    private bool TryEmitZeroScratchCopy(Node destination, Node source, int size, ulong address)
    {
        if (TryEmitOriginalZeroRangeCopy(destination, source, size, address)) return true;
        if (!IsFrameAddress(source, out int from) || !_zeroCopyScratchBuffers.Contains((from, size)) ||
            BufferAddress(from) == null) return false;
        bool toFrame = IsFrameAddress(destination, out int to);
        (HExpr Owner, TypeSig Type, int Offset)? known = null;
        int ownerStart = 0;
        if (toFrame)
        {
            if (to < (long)from + size && from < (long)to + size || FrameObjectAt(to) is not int start ||
                !_frameTypes.TryGetValue(start, out TypeSig? type)) return false;
            ownerStart = start;
            if (!_frameVars.TryGetValue((start, type.Key), out HVar? variable)) return false;
            known = (new HLocal(variable) { Type = type }, type, to - start);
        }
        else if (Eval(destination) is SRef { Location: HField { Object: { Type: { } parent } owner } field } reference)
        {
            var layout = _p.Layouts.Of(parent);
            var matches = layout.Fields.Where(f => ReferenceEquals(f.Field, field.Field) && f.Type.Key == reference.Type.Key).ToArray();
            if (layout.Known && matches.Length == 1) known = (owner, parent, matches[0].Offset);
        }
        else known = RunOf(BlockPlace(destination, size, null));
        if (known is not { } run || !IsStructType(run.Type) || Open(run.Type) || !IsFixedNativeStorage(run.Type) ||
            !StablePartialCopyOwner(run.Owner, toFrame) || !ZeroScratchStableOwner(run.Owner)) return false;
        var ownerLayout = _p.Layouts.Of(run.Type);
        if (!ownerLayout.Known || run.Offset < 0 || (long)run.Offset + size > ownerLayout.Size) return false;
        var fields = ownerLayout.Fields.Where(f => f.Offset < (long)run.Offset + size && (long)f.Offset + f.Size > run.Offset)
            .OrderBy(f => f.Offset).ToArray();
        if (fields.Length is 0 or > 4096) return false;
        var padding = new List<(int Offset, int Size)>();
        long next = run.Offset;
        foreach (FieldSlot field in fields)
        {
            if (field.Offset < next || field.Size <= 0 || (long)field.Offset + field.Size > (long)run.Offset + size ||
                field.Field.IsStatic || (field.Field.Attrs & FieldDef.InitOnly) != 0 ||
                (field.Field.Attrs & FieldDef.AccessMask) != 6 && !ReferenceEquals(field.Field.DeclaringType, _method.DeclaringType) ||
                !IsFixedNativeStorage(field.Type) || _p.Layouts.SizeOf(field.Type) is not { Known: true } extent || extent.Size != field.Size) return false;
            if (field.Offset > next) padding.Add((checked((int)next), checked(field.Offset - (int)next)));
            next = (long)field.Offset + field.Size;
        }
        if (next < (long)run.Offset + size) padding.Add((checked((int)next), checked((int)((long)run.Offset + size - next))));
        bool representedPaddingNeeded = false;
        foreach (var gap in padding)
        {
            for (int i = 0; i < gap.Size; i++) if (!IsPadding(run.Type, gap.Offset + i, 1)) return false;
            if (!toFrame || !FrameRangeZeroBeforeCopy(ownerStart, run.Type, checked(ownerStart + gap.Offset), gap.Size))
                representedPaddingNeeded = true;
        }
        List<RepresentedCopyPadding>? representedPadding = null;
        if (representedPaddingNeeded)
        {
            // PlanZeroCopyScratchBuffers already proved every original source
            // byte was zero-written and this exact copy is its sole observer.
            // Physically retain those zeros in original layout holes instead
            // of inferring target padding from DefaultOf or InitLocals.
            representedPadding = PlanOriginalPaddingCopy(run.Type, run.Offset, size, fields,
                (relative, width) => relative >= 0 && width > 0 && (long)relative + width <= size);
            if (representedPadding is not { Count: > 0 }) return false;
        }
        foreach (FieldSlot field in fields)
            Emit(new HAssign(new HField { Object = run.Owner, DeclaringType = run.Type, Field = field.Field, Type = field.Type },
                DefaultOf(field.Type)), address);
        if (representedPadding != null)
            EmitOriginalPaddingCopyWrites(run.Owner, run.Type, representedPadding, address);
        return true;
    }
}
