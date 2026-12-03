using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly HashSet<Node> _splitPointerFrameStoreTails = [];

    // Resolve one exact declared scalar without creating a frame view or
    // accepting a union. Private members stay their existing typed fields;
    // native integer fragments never manufacture a managed reference.
    private (HExpr Place, TypeSig Type)? SplitPointerScalarField(HExpr owner, TypeSig type, int offset, int size, int depth = 0)
    {
        if (depth > 12 || !IsStructType(type) || Open(type)) return null;
        TypeLayout layout = _p.Layouts.Of(type);
        if (!layout.Known || offset < 0 || (long)offset + size > layout.Size) return null;
        FieldSlot[] fields = layout.Fields.Where(f => f.Offset < (long)offset + size && (long)f.Offset + f.Size > offset).ToArray();
        if (fields.Length != 1) return null;
        FieldSlot slot = fields[0];
        if (slot.Offset < 0 || slot.Size <= 0 || (long)slot.Offset + slot.Size > layout.Size || slot.Field.IsStatic ||
            (slot.Field.Attrs & FieldDef.InitOnly) != 0 || offset < slot.Offset || (long)offset + size > (long)slot.Offset + slot.Size ||
            Open(slot.Type) || _p.Layouts.SizeOf(slot.Type) is not { Known: true, Size: > 0 } extent || extent.Size != slot.Size) return null;
        var member = new HField { Object = owner, Field = slot.Field, DeclaringType = type, Type = slot.Type };
        if (offset == slot.Offset && size == slot.Size) return (member, slot.Type);
        return SplitPointerScalarField(member, slot.Type, offset - slot.Offset, size, depth + 1);
    }

    // A pure Trunc node need not yet have a semantic-cache entry when the
    // first half of STR Q is emitted. Its original I64 load may already have
    // captured both halves as an SPair. Reuse that exact low local; do not
    // evaluate the load again or move any original read to this store.
    private HLocal? SplitPointerCapturedLength(Node input)
    {
        HLocal? captured = _sem.TryGetValue(input, out Sem? semantic) &&
            semantic is SVal { Expr: HLocal local } ? local : null;
        if (captured == null && input is { Op: Op.Trunc, Type: VT.I32, In.Length: 1 } &&
            input.In[0] is { Op: Op.Load, Type: VT.I64 } originalLoad &&
            _materialize.Contains(originalLoad) &&
            _sem.TryGetValue(originalLoad, out Sem? loaded) && loaded is SPair { Low: HLocal low })
            captured = low;
        if (captured == null || captured.Variable.AddressTaken ||
            _frameVars.Values.Contains(captured.Variable) ||
            captured.Variable.Type is not PrimitiveSig { Element: Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 } type ||
            captured.Type is { } annotation && annotation.Key != type.Key)
            return null;
        return new HLocal(captured.Variable) { Type = type };
    }

    // A single original STR Q can straddle four zero padding bytes, a complete
    // native pointer, then a 32-bit value. The lifter splits it into two I64
    // stores. Pair the exact shared SSA pointer halves, not unrelated integers.
    private bool TryEmitSplitPointerFrameStore(Node first)
    {
        if (_splitPointerFrameStoreTails.Remove(first)) return true;
        if (_ptr != 8 || _m.Image.Arch != Rewind.Binary.CpuArch.Arm64 || first.Dead || first.Op != Op.Store ||
            first.In.Length != 2 || first.Block is not { } block || !ReferenceEquals(_node, first) ||
            first.In[1] is not { Op: Op.Concat, Type: VT.I64, In.Length: 2 } lower ||
            lower.In[0] is not { Op: Op.Trunc, Type: VT.I32, In.Length: 1 } lowPointer ||
            lower.In[1].Type != VT.I32 || !lower.In[1].IsConstValue(0) ||
            lowPointer.In[0] is not { Type: VT.I64 } pointer ||
            !_sem.TryGetValue(pointer, out Sem? pointerSem) || pointerSem is not SVal { Expr: HLocal pointerValue } ||
            pointerValue.Variable.Type is not PointerSig pointerType ||
            pointerValue.Type is { } pointerAnnotation && pointerAnnotation.Key != pointerType.Key ||
            pointerValue.Variable.AddressTaken || _frameVars.Values.Contains(pointerValue.Variable) ||
            !IsFrameAddress(first.In[0], out int start) || start >= 0 || (long)start + 16 > 0 ||
            !_m.Image.IsMapped(first.Addr, 4) || _pieceMembers.Contains(first) || _fillMembers.Contains(first) ||
            _spillStores.Contains(first) || _caughtStores.Contains(first)) return false;
        A64Instruction instruction = A64Decoder.Decode(_m.Image.U32(first.Addr), first.Addr);
        if (instruction.Op != A64Op.Str || !instruction.Vector || instruction.Size != 16 ||
            instruction.Mode is not (A64Mode.Offset or A64Mode.RegOffset)) return false;
        int position = block.Nodes.IndexOf(first);
        if (position < 0) return false;
        Node? second = null;
        for (int i = position + 1; i < block.Nodes.Count && i <= position + 8; i++)
        {
            Node candidate = block.Nodes[i];
            if (candidate.Dead) continue;
            if (candidate.Op == Op.Store) { second = candidate; break; }
            // The only intervening live operations may calculate a constant
            // frame address. Calls, reads, branches and arbitrary arithmetic
            // would change the original evaluation/effect boundary.
            if (candidate.Op == Op.Const && candidate.Type == VT.I64) continue;
            if (candidate.Type != VT.I64 || candidate.Op is not (Op.Add or Op.Sub) ||
                !IsFrameAddress(candidate, out _)) return false;
        }
        if (second == null || !ReferenceEquals(second.Block, block) || second.Addr != first.Addr || second.In.Length != 2 ||
            !IsFrameAddress(second.In[0], out int upperStart) || (long)start + 8 != upperStart ||
            second.In[1] is not { Op: Op.Concat, Type: VT.I64, In.Length: 2 } upper ||
            upper.In[1] is not { Op: Op.Trunc, Type: VT.I32, In.Length: 1 } highPointer ||
            highPointer.In[0] is not { Op: Op.ShrU, Type: VT.I64, In.Length: 2 } shifted ||
            !ReferenceEquals(shifted.In[0], pointer) || !shifted.In[1].IsConstValue(32) ||
            upper.In[0].Type != VT.I32 || SplitPointerCapturedLength(upper.In[0]) is not { } lengthValue ||
            _pieceMembers.Contains(second) || _fillMembers.Contains(second) || _spillStores.Contains(second) ||
            _caughtStores.Contains(second) || _splitPointerFrameStoreTails.Contains(second)) return false;
        var owners = _frameTypes.Where(p => _p.Layouts.SizeOf(p.Value) is { Known: true, Size: > 0 } e &&
            p.Key <= start && (long)p.Key + e.Size >= (long)start + 16).ToArray();
        if (owners.Length != 1) return false;
        int ownerStart = owners[0].Key; TypeSig ownerType = owners[0].Value;
        if (!IsStructType(ownerType) || Open(ownerType) || !IsFixedNativeStorage(ownerType) ||
            !IsPadding(ownerType, start - ownerStart, 4)) return false;
        bool SameOwner(int at, TypeSig type)
        {
            var extent = _p.Layouts.SizeOf(type);
            if (!extent.Known || extent.Size <= 0) return false;
            if (at >= (long)start + 16 || (long)at + extent.Size <= start) return true;
            return at == ownerStart && type.Key == ownerType.Key;
        }
        if (_frameTypes.Any(p => !SameOwner(p.Key, p.Value)) || RefinedFrameTypes.Any(p => !SameOwner(p.Key, p.Value)) ||
            _frameVars.Any(p => !SameOwner(p.Key.Offset, p.Value.Type)) ||
            _rawCells.Any(p => p.Value <= 0 || p.Key < (long)start + 16 && start < (long)p.Key + p.Value) ||
            _stackBuffers.Any(p => p.Key < (long)start + 16 && start < (long)p.Key + p.Value.Size) ||
            _fakeBoxes.Any(p => !_p.Layouts.SizeOf(p.Value).Known ||
                p.Key < (long)start + 16 && start < (long)p.Key + _header + Math.Max(1, _p.Layouts.SizeOf(p.Value).Size))) return false;
        // Declaring a known, unique frame owner has no memory/evaluation effect.
        // The first store may precede the ordinary place resolver's declaration.
        var owner = new HLocal(FrameVar(ownerStart, ownerType)) { Type = ownerType };
        var pointerTarget = SplitPointerScalarField(owner, ownerType, start - ownerStart + 4, 8);
        var lengthTarget = SplitPointerScalarField(owner, ownerType, start - ownerStart + 12, 4);
        if (pointerTarget is not { } pointerPlace || pointerPlace.Type is not PointerSig || pointerPlace.Type.Key != pointerType.Key ||
            lengthTarget is not { } lengthPlace || lengthPlace.Type.Key != lengthValue.Type!.Key) return false;
        HExpr? padding = null;
        if (!FrameRangeZeroBeforeCopy(ownerStart, ownerType, start, 4))
        {
            // Preserve the original four zero bytes as real storage. This
            // cannot use InitLocals, assume unknown padding, or discard it.
            padding = OriginalPaddingStore(owner, ownerType, start - ownerStart, 4);
            if (padding == null) return false;
        }
        // Both halves are the same original nonthrowing STR Q in one block,
        // including when that block is inside a try. Only already captured
        // scalar locals and a complete private-frame value are used here: no
        // call, heap dereference, address escape, or handler edge is moved.
        // All values below were captured before this original STR Q. The new
        // backing field occupies exactly its pre-existing alignment hole.
        if (padding != null) Emit(new HAssign(padding, new HConst(0, _uint)), first.Addr);
        Emit(new HAssign(pointerPlace.Place, new HLocal(pointerValue.Variable) { Type = pointerType }), first.Addr);
        Emit(new HAssign(lengthPlace.Place, lengthValue), first.Addr);
        _splitPointerFrameStoreTails.Add(second);
        return true;
    }
}
