using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Keep a NativeArray element's actual owner when memcpy snapshots only
    // its trailing fields. A raw void* by itself supplies no such evidence.
    private bool TryEmitNativeArrayTailToFrame(Node destination, Node source, int size, ulong address)
    {
        if (size is <= 0 or > 65536 || !IsFrameAddress(destination, out int frame) ||
            IsFrameAddress(source, out _) ||
            Decompose(source) is not { BaseSem: SVal } parts ||
            RunOf(NativeArrayElementBlockPlace(source, size)) is not { } run ||
            WholePublicFieldRange(_p.Layouts.Of(run.Type), run.Offset, size) is not { Length: > 1 and <= 256 } fields ||
            fields.Any(f => !ExactNumericalValue(f.Type, []))) return false;
        if (parts.BaseSem is SVal { Expr: HLocal buffer } &&
            !buffer.Variable.AddressTaken && !_frameVars.Values.Contains(buffer.Variable) &&
            (parts.Index == null || ZeroScratchStableIndex(Value(parts.Index))))
        {
            // The original NativeArray buffer and every index are snapshots.
        }
        else
        {
            // The graph can snapshot the fully computed native address while
            // retaining an inline m_Buffer expression in Decompose. Reuse that
            // actual address local instead of re-reading the container later.
            // The complete element is numeric with no padding or runtime-sized
            // containers, so its original field offsets remain exact.
            if (!_sem.TryGetValue(source, out Sem? saved) ||
                saved is not SVal { Expr: HLocal captured } ||
                captured.Variable.Type is not PointerSig capturedType ||
                captured.Type is { } annotation && annotation.Key != capturedType.Key ||
                captured.Variable.AddressTaken || _frameVars.Values.Contains(captured.Variable) ||
                !ExactNumericalValue(run.Type, [])) return false;
            HExpr elementBase = new HConv(HConvKind.U,
                new HLocal(captured.Variable) { Type = capturedType }) { Type = _m.Sigs.Pointer(_byte) };
            if (run.Offset != 0)
                elementBase = new HBinary(HBinaryOp.Add, elementBase,
                    new HConv(HConvKind.I, new HConst(-(long)run.Offset, _long)) { Type = _nint })
                    { Type = _m.Sigs.Pointer(_byte) };
            run = (new HDeref(elementBase) { Type = run.Type }, run.Type, run.Offset);
        }
        long end = (long)frame + size;
        if (end > int.MaxValue ||
            _stackBuffers.Any(p => p.Key < end && frame < (long)p.Key + p.Value.Size) ||
            _fakeBoxes.Any(p => !_p.Layouts.SizeOf(p.Value).Known ||
                p.Key < end && frame < (long)p.Key + _header + Math.Max(1, _p.Layouts.SizeOf(p.Value).Size))) return false;
        bool ExactView(int at, TypeSig type)
        {
            var extent = _p.Layouts.SizeOf(type);
            if (!extent.Known || extent.Size <= 0) return false;
            if (at >= end || (long)at + extent.Size <= frame) return true;
            return fields.Any(f => at >= (long)frame + f.Offset - run.Offset &&
                (long)at + extent.Size <= (long)frame + f.Offset - run.Offset + f.Size &&
                CompatibleCopiedFrameView(f.Type, checked(at - frame - f.Offset + run.Offset), type, extent.Size));
        }
        // A raw integer vote from a later scalar read can be wholly inside a
        // proven numerical field. Permit that vote only for refinement; the
        // next build must remove it before any typed copy is emitted.
        foreach (var cell in _rawCells)
        {
            if (cell.Value <= 0) return false;
            if (cell.Key >= end || (long)cell.Key + cell.Value <= frame) continue;
            TypeSig? cellType = cell.Value switch { 1 => _byte, 2 => _ushort, 4 => _uint, 8 => _ulong, _ => null };
            if (cellType == null || !ExactView(cell.Key, cellType)) return false;
        }
        if (_frameTypes.Any(p => !ExactView(p.Key, p.Value)) ||
            RefinedFrameTypes.Any(p => !ExactView(p.Key, p.Value)) ||
            _frameVars.Any(p => !ExactView(p.Key.Offset, p.Value.Type))) return false;
        // Validate the entire range before recording its first refinement.
        // Reuse the existing numeric storage-view proof (for example two
        // float leaves spilled through an Int64); no pointer, padding, crossing
        // field view or competing lifetime is admitted by that proof.
        bool changed = false;
        foreach (FieldSlot field in fields)
        {
            int at = checked(frame + field.Offset - run.Offset);
            if (IsStructType(field.Type))
                changed |= PromoteCompatibleFrameOwner(at, field.Size, field.Type, refine: true);
            else if (!_frameTypes.TryGetValue(at, out TypeSig? scalar) || scalar.Key != field.Type.Key)
            {
                // CopiesWhole intentionally excludes primitive fields. The
                // complete tail range above has already proved every view and
                // each whole numerical field, including these Int32 members.
                foreach (int key in _frameTypes.Keys.Where(key => key >= at && (long)key < (long)at + field.Size).ToArray())
                    _frameTypes.Remove(key);
                foreach (int key in RefinedFrameTypes.Keys.Where(key => key >= at && (long)key < (long)at + field.Size).ToArray())
                    RefinedFrameTypes.Remove(key);
                _frameTypes[at] = field.Type;
                RefinedFrameTypes[at] = field.Type;
                FrameTypesRefined = true;
                changed = true;
            }
        }
        // Earlier uses must be rebuilt against the newly established fields.
        if (changed) return false;
        if (_rawCells.Any(p => p.Key < end && frame < (long)p.Key + p.Value)) return false;
        foreach (FieldSlot field in fields)
        {
            int at = checked(frame + field.Offset - run.Offset);
            if (!_frameTypes.TryGetValue(at, out TypeSig? type) || type.Key != field.Type.Key) return false;
        }
        var snapshots = new HVar[fields.Length];
        for (int i = 0; i < fields.Length; i++)
        {
            var field = fields[i]; snapshots[i] = _h.NewLocal(field.Type, "copy");
            Emit(new HAssign(new HLocal(snapshots[i]) { Type = field.Type },
                new HField { Object = run.Owner, DeclaringType = run.Type, Field = field.Field, Type = field.Type }), address);
        }
        for (int i = 0; i < fields.Length; i++)
        {
            var field = fields[i]; int at = checked(frame + field.Offset - run.Offset);
            Emit(new HAssign(new HLocal(FrameVar(at, field.Type)) { Type = field.Type },
                new HLocal(snapshots[i]) { Type = field.Type }), address);
        }
        return true;
    }
}
