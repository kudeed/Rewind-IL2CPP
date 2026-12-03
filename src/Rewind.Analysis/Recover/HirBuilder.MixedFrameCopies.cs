using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Prove the value of a native stack byte range immediately before the
    // original copy. Later observations are allowed: omitting a write of the
    // same already-zero padding bytes preserves them, even if later read.
    // This does not permit an incoming This argument to hide unknown padding.
    private bool FrameRangeZeroBeforeCopy(int ownerStart, TypeSig owner, int start, int size)
    {
        if (_node is not { Block: { } copyBlock } current || _cfg == null || size is <= 0 or > 256 ||
            copyBlock.Scope != -1 || !copyBlock.Nodes.Contains(current) || !_cfg.IsReachable(copyBlock) ||
            _p.Layouts.SizeOf(owner) is not { Known: true, Size: > 0 } ownerExtent ||
            start < ownerStart || (long)start + size > (long)ownerStart + ownerExtent.Size ||
            !_frameVars.TryGetValue((ownerStart, owner.Key), out HVar? ownerVariable) || ownerVariable == null) return false;
        long end = (long)start + size;
        var before = new HashSet<Block> { copyBlock }; var pending = new Stack<Block>();
        foreach (Block pred in copyBlock.Preds) pending.Push(pred);
        while (pending.Count != 0)
        {
            Block block = pending.Pop();
            if (!before.Add(block)) continue;
            if (before.Count > 4096) return false;
            foreach (Block pred in block.Preds) pending.Push(pred);
        }
        if (before.Any(b => b.Scope != -1 || !_fn.Blocks.Contains(b) ||
            b.Preds.Any(p => !_fn.Blocks.Contains(p) || !p.Succs.Contains(b)) ||
            b.Succs.Any(s => !_fn.Blocks.Contains(s) || !s.Preds.Contains(b)))) return false;
        // A later iteration could execute instructions after the original
        // copy before another copy. Keep that case outside this finite proof.
        if (copyBlock.Succs.Any(before.Contains)) return false;
        bool Relevant(Node node) => !node.Dead && node.Block != null && before.Contains(node.Block) &&
            (!ReferenceEquals(node.Block, copyBlock) || node.Block.Nodes.Contains(node) &&
                node.Block.Nodes.IndexOf(node) < node.Block.Nodes.IndexOf(current));
        bool Dominates(Node node) => node.Block != null && (ReferenceEquals(node.Block, copyBlock)
            ? node.Block.Nodes.IndexOf(node) < node.Block.Nodes.IndexOf(current)
            : _cfg.Dominates(node.Block, copyBlock));
        bool Overlap(int at, int bytes) => bytes > 0 && at < end && start < (long)at + bytes;
        var written = new bool[size];
        void Zero(Node node, int at, int bytes)
        {
            if (!Dominates(node)) return;
            for (long p = Math.Max(at, start); p < Math.Min((long)at + bytes, end); p++) written[(int)(p - start)] = true;
        }
        bool FrameDependent(Node value, HashSet<Node> seen)
        {
            if (!seen.Add(value) || value.Op is Op.Load or Op.Call or Op.Proj) return false;
            if (_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp) && ReferenceEquals(value, sp)) return true;
            return value.In.Any(input => FrameDependent(input, seen));
        }
        long[] padding = Enumerable.Range(0, size).Select(i => (long)start + i).ToArray();
        foreach (Node node in _fn.Blocks.Where(before.Contains).SelectMany(b => b.Phis.Concat(b.Nodes)).Where(Relevant))
        {
            if (node.Op == Op.Store)
            {
                if (node.In.Length != 2 || FrameDependent(node.In[1], [])) return false;
                if (!IsFrameAddress(node.In[0], out int at))
                {
                    if (FrameDependent(node.In[0], [])) return false;
                    continue;
                }
                int bytes = node.In[1].Type.Bytes();
                if (bytes <= 0) return false;
                if (!Overlap(at, bytes)) continue;
                if (!node.In[1].IsConstValue(0)) return false;
                // A scalar zero store to implicit padding may itself have no
                // managed representation. It cannot establish this proof.
                continue;
            }
            if (node.Op is Op.Call or Op.TailCall)
            {
                var operation = BlockCopies.Of(node, _p.Helpers, tail: true);
                if (operation is { Bytes: <= 0 }) return false;
                if (operation == null && (node.Aux is not CallInfo { Indirect: false, Intrinsic: null } info ||
                    _p.Resolve(info.Target) is { IsManaged: false, Helper: null })) return false;
                for (int input = 0; input < node.In.Length; input++)
                {
                    if (!IsFrameAddress(node.In[input], out int at))
                    {
                        if (FrameDependent(node.In[input], [])) return false;
                        continue;
                    }
                    if (operation is { Bytes: > 0 } memory &&
                        (input == memory.DestinationInput || memory.IsCopy && input == memory.OperandInput))
                    {
                        if (input != memory.DestinationInput || !Overlap(at, memory.Bytes)) continue;
                        if (memory.IsCopy || !memory.Operand.IsConstValue(0)) return false;
                        // Only a real, already emitted whole-owner default
                        // guarantees target padding was initialized in the
                        // managed representation too. Native-only pad stores
                        // cannot borrow this route.
                        if (at == ownerStart && memory.Bytes == ownerExtent.Size &&
                            _h.Blocks.Where(b => b.Id == node.Block!.Id).SelectMany(b => b.Statements).OfType<HAssign>().Any(a =>
                                a.Address == node.Addr && a.Target is HLocal local && ReferenceEquals(local.Variable, ownerVariable) &&
                                a.Value is HTypeExpr { Op: HTypeOp.Default } zero && zero.Target.Key == owner.Key))
                            Zero(node, at, memory.Bytes);
                        continue;
                    }
                    if (!KnownStackCallAvoidsPadding(node, input, at, padding)) return false;
                }
                continue;
            }
            // A load does not alter the byte value, and every stack-address
            // store/call above is checked. Unknown effects remain a barrier.
            if (!Enum.IsDefined(node.Op)) return false;
        }
        return written.All(value => value);
    }

    private bool TryEmitMixedZeroFrameCopy(Node destination, Node sourceAddress, int size, ulong address)
    {
        if (TryEmitZeroScratchCopy(destination, sourceAddress, size, address)) return true;
        if (_ptr != 8 || size is <= 0 or > 65536 || _node == null ||
            !IsFrameAddress(destination, out int target) || !IsFrameAddress(sourceAddress, out int source) ||
            (long)target + size > int.MaxValue || (long)source + size > int.MaxValue ||
            target < (long)source + size && source < (long)target + size ||
            FrameObjectAt(target) is not int ownerStart || !_frameTypes.TryGetValue(ownerStart, out TypeSig? owner) ||
            !IsStructType(owner) || Open(owner) || !IsFixedNativeStorage(owner)) return false;
        int offset = target - ownerStart; var layout = _p.Layouts.Of(owner);
        if (!layout.Known || offset < 0 || (long)offset + size > layout.Size) return false;
        FieldSlot[] fields = layout.Fields.Where(f => f.Offset < (long)offset + size &&
            (long)f.Offset + f.Size > offset).OrderBy(f => f.Offset).ToArray();
        if (fields.Length is < 2 or > 256) return false;
        var plan = new List<(FieldSlot Field, int Source, HVar? Existing, bool Zero)>();
        var gaps = new List<(int Relative, int Size)>();
        long next = offset;
        foreach (FieldSlot field in fields)
        {
            if (field.Offset < next || field.Size <= 0 || (long)field.Offset + field.Size > (long)offset + size ||
                field.Field.IsStatic || (field.Field.Attrs & FieldDef.InitOnly) != 0 ||
                (field.Field.Attrs & FieldDef.AccessMask) != 6 && !ReferenceEquals(field.Field.DeclaringType, _method.DeclaringType) ||
                !IsFixedNativeStorage(field.Type) || _p.Layouts.SizeOf(field.Type) is not { Known: true } extent || extent.Size != field.Size) return false;
            if (field.Offset > next) gaps.Add((checked((int)next - offset), checked(field.Offset - (int)next)));
            int relative = field.Offset - offset, at = checked(source + relative);
            bool zero = ProvenZeroCopyRange(source, relative, field.Size);
            // A complete proven all-zero field is default(T), including bool
            // and its own padding. Only a live value requires byte-exact tiling.
            if (!zero && !TiledCopyExactValue(field.Type)) return false;
            HVar? existing = null;
            if (!zero && (!_frameTypes.TryGetValue(at, out TypeSig? held) || held.Key != field.Type.Key ||
                !_frameVars.TryGetValue((at, field.Type.Key), out existing) || existing == null || existing.Type.Key != field.Type.Key ||
                !ProvenInitializedFieldCopyRange(source, relative, field.Size))) return false;
            plan.Add((field, at, existing, zero)); next = (long)field.Offset + field.Size;
        }
        if (next < (long)offset + size) gaps.Add((checked((int)next - offset), checked((int)((long)offset + size - next))));
        if (gaps.Count == 0 || !plan.Any(p => p.Zero) || !plan.Any(p => !p.Zero)) return false;
        foreach (var gap in gaps)
        {
            if (gap.Size > 256) return false;
            for (int i = 0; i < gap.Size; i++) if (!IsPadding(owner, offset + gap.Relative + i, 1)) return false;
            if (!ProvenZeroCopyRange(source, gap.Relative, gap.Size) ||
                !FrameRangeZeroBeforeCopy(ownerStart, owner, checked(target + gap.Relative), gap.Size)) return false;
        }
        bool SourceView(int at, TypeSig type)
        {
            var extent = _p.Layouts.SizeOf(type);
            if (!extent.Known || extent.Size <= 0) return false;
            if (at >= (long)source + size || (long)at + extent.Size <= source) return true;
            if (at < source || (long)at + extent.Size > (long)source + size || !IsFixedNativeStorage(type)) return false;
            if (plan.Any(p => p.Source == at && p.Field.Type.Key == type.Key && p.Field.Size == extent.Size)) return true;
            return type is PrimitiveSig { Element: Rewind.Runtime.Il2CppTypeEnum.I4 or Rewind.Runtime.Il2CppTypeEnum.U4 or
                Rewind.Runtime.Il2CppTypeEnum.I8 or Rewind.Runtime.Il2CppTypeEnum.U8 } &&
                ProvenZeroCopyRange(source, at - source, extent.Size);
        }
        bool TargetView(int at, TypeSig type)
        {
            var extent = _p.Layouts.SizeOf(type);
            if (!extent.Known || extent.Size <= 0) return false;
            if (at >= (long)target + size || (long)at + extent.Size <= target) return true;
            return at == ownerStart && type.Key == owner.Key && extent.Size == layout.Size;
        }
        foreach (var views in new[] { _frameTypes, RefinedFrameTypes })
            foreach (var (at, type) in views) if (!SourceView(at, type) || !TargetView(at, type)) return false;
        foreach (var view in _frameVars)
            if (!SourceView(view.Key.Offset, view.Value.Type) || !TargetView(view.Key.Offset, view.Value.Type)) return false;
        if (_rawCells.Any(p => p.Value <= 0 || p.Key < (long)source + size && source < (long)p.Key + p.Value ||
                p.Key < (long)target + size && target < (long)p.Key + p.Value) ||
            _stackBuffers.Any(p => p.Key < (long)source + size && source < (long)p.Key + p.Value.Size ||
                p.Key < (long)target + size && target < (long)p.Key + p.Value.Size) ||
            _fakeBoxes.Any(p => !_p.Layouts.SizeOf(p.Value).Known ||
                p.Key < (long)source + size && source < (long)p.Key + _header + Math.Max(1, _p.Layouts.SizeOf(p.Value).Size) ||
                p.Key < (long)target + size && target < (long)p.Key + _header + Math.Max(1, _p.Layouts.SizeOf(p.Value).Size))) return false;
        // The first emitted write is after every source value is snapshotted.
        // A NativeArray is copied as the entire real container, including the
        // target runtime's additional Editor safety state; no header is rebuilt.
        var snapshots = new HVar[plan.Count];
        for (int i = 0; i < plan.Count; i++)
        {
            var part = plan[i]; snapshots[i] = _h.NewLocal(part.Field.Type, "copy");
            HExpr value = part.Zero ? DefaultOf(part.Field.Type) : new HLocal(part.Existing!) { Type = part.Field.Type };
            Emit(new HAssign(new HLocal(snapshots[i]) { Type = part.Field.Type }, value), address);
        }
        HExpr targetOwner = new HLocal(FrameVar(ownerStart, owner)) { Type = owner };
        for (int i = 0; i < plan.Count; i++)
            Emit(new HAssign(new HField { Object = targetOwner, DeclaringType = owner, Field = plan[i].Field.Field, Type = plan[i].Field.Type },
                new HLocal(snapshots[i]) { Type = plan[i].Field.Type }), address);
        return true;
    }
}
