using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record IndexedFrameCell(long Offset, int Size, TypeSig Type, HVar Variable);
    private sealed record IndexedFrameProof(int Start, TypeSig Owner, FieldSlot[] Fields, TypeSig Type,
        HVar? Buffer = null, int BufferOffset = 0);
    private readonly Dictionary<Node, List<IndexedFrameCell>> _indexedFrameCells = [];
    private static readonly bool NoIndexedFrameCells =
        Environment.GetEnvironmentVariable("REWIND_NO_INDEXED_FRAME_CELLS") != null;

    private static bool FrameChoiceAddress(Node node, out Node choice, out long offset)
    {
        choice = node; offset = 0;
        for (int depth = 0; depth < 24; depth++)
        {
            if (choice.Type != VT.I64) return false;
            if (choice.Op is Op.Phi or Op.Select) return true;
            if (choice.In.Length != 2) return false;
            long delta; Node next;
            if (choice.Op == Op.Add && choice.In[1].IsConst)
            { delta = IrBuilder.SImm(choice.In[1]); next = choice.In[0]; }
            else if (choice.Op == Op.Add && choice.In[0].IsConst)
            { delta = IrBuilder.SImm(choice.In[0]); next = choice.In[1]; }
            else if (choice.Op == Op.Sub && choice.In[1].IsConst)
            {
                long amount = IrBuilder.SImm(choice.In[1]);
                if (amount == long.MinValue) return false;
                delta = -amount; next = choice.In[0];
            }
            else return false;
            try { offset = checked(offset + delta); }
            catch (OverflowException) { return false; }
            choice = next;
        }
        return false;
    }

    private static bool IndexedFrameScalar(TypeSig type) => type is PrimitiveSig
    {
        Element: Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
            Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8
    };

    // Proof is read-only: no FramePlace/FrameVar, evaluation, diagnostics,
    // conflicts, new locals or new frame views during optional planning.
    private IndexedFrameProof? ProveIncomingFrameCell(Node incoming, long displacement, int size)
    {
        if (StackOffsetOf(incoming, 0) is not int original) return null;
        long at;
        try { at = checked(original + displacement); }
        catch (OverflowException) { return null; }
        if (at < int.MinValue || at > int.MaxValue - size) return null;
        foreach (var (start, buffer) in _stackBuffers)
        {
            if (at < start || at >= (long)start + buffer.Size) continue;
            if (at + size > (long)start + buffer.Size) return null;
            TypeSig bits = TypeForBits(VTExtensions.IntOfBytes(size));
            return new IndexedFrameProof(start, _byte, [], bits, buffer.Pointer, (int)(at - start));
        }
        foreach (var (start, owner) in _frameTypes.OrderByDescending(pair => pair.Key))
        {
            var extent = _p.Layouts.SizeOf(owner);
            if (at < start || at >= (long)start + Math.Max(1, extent.Size)) continue;
            if (!extent.Known || at + size > (long)start + extent.Size || !IsFixedNativeStorage(owner)) return null;
            long relative = at - start;
            TypeSig current = owner;
            var fields = new List<FieldSlot>();
            for (int depth = 0; depth < 16; depth++)
            {
                var currentSize = _p.Layouts.SizeOf(current);
                if (!currentSize.Known || currentSize.Size <= 0) return null;
                if (IndexedFrameScalar(current))
                    return relative == 0 && currentSize.Size == size
                        ? new IndexedFrameProof(start, owner, fields.ToArray(), current) : null;
                if (!IsStructType(current)) return null;
                TypeLayout layout = _p.Layouts.Of(current);
                if (!layout.Known) return null;
                var choices = layout.Fields.Where(field => !field.Field.IsStatic &&
                    field.Offset <= relative && relative + size <= (long)field.Offset + field.Size).ToArray();
                if (choices.Length != 1) return null; // No union alias guess.
                FieldSlot selected = choices[0];
                if (_p.Layouts.SizeOf(selected.Type) is not { Known: true } fieldSize ||
                    fieldSize.Size != selected.Size) return null;
                fields.Add(selected); relative -= selected.Offset; current = selected.Type;
            }
            return null;
        }
        foreach (var (start, width) in _rawCells)
        {
            if (at < start || at >= (long)start + width) continue;
            if (at != start || size != width) return null;
            TypeSig type = TypeForBits(VTExtensions.IntOfBytes(size));
            return new IndexedFrameProof(start, type, [], type);
        }
        // An existing exact scalar view is evidence; never create a new
        // independent interpretation of previously untyped neighboring bytes.
        var existing = _frameVars.Where(pair => pair.Key.Offset == at &&
            IndexedFrameScalar(pair.Value.Type) &&
            _p.Layouts.SizeOf(pair.Value.Type) is { Known: true } e && e.Size == size).ToArray();
        if (existing.Length != 1) return null;
        TypeSig held = existing[0].Value.Type;
        return new IndexedFrameProof((int)at, held, [], held);
    }

    private HExpr MaterializeIndexedFrameCell(IndexedFrameProof proof)
    {
        if (proof.Buffer is { } buffer)
        {
            HExpr pointer = new HLocal(buffer) { Type = buffer.Type };
            if (proof.BufferOffset != 0)
                pointer = new HBinary(HBinaryOp.Add, pointer, new HConst(proof.BufferOffset, _int))
                    { Type = buffer.Type };
            return new HDeref(pointer) { Type = proof.Type };
        }
        HExpr location = new HLocal(FrameVar(proof.Start, proof.Owner)) { Type = proof.Owner };
        TypeSig owner = proof.Owner;
        foreach (FieldSlot field in proof.Fields)
        {
            location = new HField { Object = location, Field = field.Field, DeclaringType = owner, Type = field.Type };
            owner = field.Type;
        }
        return location;
    }

    private HExpr IndexedFrameAddress(IndexedFrameProof proof, TypeSig result)
    {
        HExpr address = new HAddressOf(MaterializeIndexedFrameCell(proof)) { Type = _m.Sigs.ByRef(proof.Type) };
        // Only exact unmanaged frame cells enter this bit-view. No managed
        // object/interior heap reference or guessed owner is converted.
        return result is PointerSig ? new HConv(HConvKind.U, address) { Type = result } : address;
    }

    private void PlanIndexedFramePhi(Node phi)
    {
        if (NoIndexedFrameCells || phi.Type != VT.I64 || phi.Block == null ||
            phi.In.Length < 2 || phi.In.Length != phi.Block.Preds.Count ||
            phi.In.Any(input => ReferenceEquals(input, phi) || StackOffsetOf(input, 0) == null) ||
            _indexedFrameCells.ContainsKey(phi)) return;
        var requests = new HashSet<(long Offset, int Size)>();
        var pending = new Stack<Node>(); var visited = new HashSet<Node>(); pending.Push(phi);
        while (pending.TryPop(out Node? address))
        {
            if (!visited.Add(address)) continue;
            if (visited.Count > 128 || !FrameChoiceAddress(address, out Node root, out long offset) ||
                !ReferenceEquals(root, phi) || !_uses.TryGetValue(address, out List<Node>? uses)) return;
            foreach (Node use in uses)
            {
                if (use.Dead) continue;
                if (use.Op is Op.Load or Op.Store)
                {
                    if (use.In.Length != (use.Op == Op.Load ? 1 : 2) ||
                        !ReferenceEquals(use.In[0], address) ||
                        use.Op == Op.Store && ReferenceEquals(use.In[1], address)) return;
                    int width = (use.Op == Op.Load ? use.Type : use.In[1].Type).Bytes();
                    if (width is not (1 or 2 or 4 or 8)) return;
                    requests.Add((offset, width));
                }
                else if (FrameChoiceAddress(use, out Node derived, out _) && ReferenceEquals(derived, phi))
                    pending.Push(use);
                else return;
            }
        }
        var cells = new List<IndexedFrameCell>();
        foreach (var request in requests.OrderBy(r => r.Offset).ThenBy(r => r.Size))
        {
            IndexedFrameProof?[] proofs = phi.In.Select(input =>
                ProveIncomingFrameCell(input, request.Offset, request.Size)).ToArray();
            if (proofs.Any(proof => proof == null)) continue;
            TypeSig first = proofs[0]!.Type;
            bool same = proofs.All(proof => proof!.Type.Key == first.Key);
            TypeSig type = same ? first : TypeForBits(VTExtensions.IntOfBytes(request.Size));
            TypeSig reference = same ? _m.Sigs.ByRef(type) : _m.Sigs.Pointer(_byte);
            cells.Add(new IndexedFrameCell(request.Offset, request.Size, type, _h.NewLocal(reference, "cell")));
        }
        if (cells.Count != 0) _indexedFrameCells[phi] = cells;
    }

    private void AppendIndexedFramePhiCopies(Block from, Block to, List<HAssign> copies)
    {
        int edge = to.Preds.IndexOf(from);
        if (edge < 0) return;
        foreach (Node phi in to.Phis)
        {
            if (!_indexedFrameCells.TryGetValue(phi, out List<IndexedFrameCell>? cells)) continue;
            if (edge >= phi.In.Length) throw new InvalidOperationException("Indexed frame phi edge mismatch");
            foreach (IndexedFrameCell cell in cells)
            {
                IndexedFrameProof? proof = ProveIncomingFrameCell(phi.In[edge], cell.Offset, cell.Size);
                if (proof == null || cell.Variable.Type is ByRefSig && proof.Type.Key != cell.Type.Key)
                    throw new InvalidOperationException("Indexed frame phi incoming storage changed");
                copies.Add(new HAssign(new HLocal(cell.Variable) { Type = cell.Variable.Type },
                    IndexedFrameAddress(proof, cell.Variable.Type)));
            }
        }
    }

    private Place? IndexedFrameChoicePlace(Node address, int size)
    {
        if (NoIndexedFrameCells || size is not (1 or 2 or 4 or 8) ||
            !FrameChoiceAddress(address, out Node choice, out long offset)) return null;
        if (choice.Op == Op.Phi && _indexedFrameCells.TryGetValue(choice, out List<IndexedFrameCell>? cells))
        {
            IndexedFrameCell? cell = cells.SingleOrDefault(c => c.Offset == offset && c.Size == size);
            if (cell != null)
                return new PLocation(new HDeref(new HLocal(cell.Variable) { Type = cell.Variable.Type })
                    { Type = cell.Type }, cell.Type);
        }
        if (choice.Op != Op.Select || choice.In.Length != 3 ||
            ProveIncomingFrameCell(choice.In[1], offset, size) is not { } yes ||
            ProveIncomingFrameCell(choice.In[2], offset, size) is not { } no) return null;
        bool same = yes.Type.Key == no.Type.Key;
        TypeSig type = same ? yes.Type : TypeForBits(VTExtensions.IntOfBytes(size));
        TypeSig reference = same ? _m.Sigs.ByRef(type) : _m.Sigs.Pointer(_byte);
        var pick = new HSelect(Condition(choice.In[0]), IndexedFrameAddress(yes, reference),
            IndexedFrameAddress(no, reference)) { Type = reference };
        return new PLocation(new HDeref(pick) { Type = type }, type);
    }
}
