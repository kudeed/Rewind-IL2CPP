using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A complete destination sequence gives each original source header its
    // closed type. Prove every existing storage view first, then let the usual
    // frame-refinement rebuild re-express the original stores in those owners.
    private bool TiledFrameCopySource(Node source, int destination, int size,
        IReadOnlyList<(int Start, TypeSig Type, int Size)> destinations, out List<HExpr> fields)
    {
        fields = [];
        if (!IsFrameAddress(source, out int first) || first >= 0 ||
            (long)first + size > 0 || (long)first < (long)destination + size && (long)destination < (long)first + size)
            return false;
        long end = (long)first + size;
        var plan = new List<(int Start, TypeSig Type, int Size)>();
        foreach (var owner in destinations)
        {
            long at = (long)first + owner.Start - destination;
            if (at < int.MinValue || at > int.MaxValue) return false;
            plan.Add(((int)at, owner.Type, owner.Size));
        }
        bool Compatible(int at, TypeSig type)
        {
            var extent = _p.Layouts.SizeOf(type);
            if (!extent.Known || extent.Size <= 0) return false;
            if (at >= end || (long)at + extent.Size <= first) return true;
            var enclosing = plan.Where(p => p.Start <= at && (long)p.Start + p.Size >= (long)at + extent.Size).ToArray();
            return enclosing.Length == 1 &&
                CompatibleCopiedFrameView(enclosing[0].Type, at - enclosing[0].Start, type, extent.Size);
        }
        if (_frameTypes.Any(p => !Compatible(p.Key, p.Value)) ||
            RefinedFrameTypes.Any(p => !Compatible(p.Key, p.Value)) ||
            _frameVars.Any(p => !Compatible(p.Key.Offset, p.Value.Type)) ||
            _rawCells.Any(p => p.Value <= 0 || p.Key < end && first < (long)p.Key + p.Value) ||
            _stackBuffers.Any(p => p.Key < end && first < (long)p.Key + p.Value.Size) ||
            _fakeBoxes.Any(p => !_p.Layouts.SizeOf(p.Value).Known ||
                p.Key < end && first < (long)p.Key + _header + Math.Max(1, _p.Layouts.SizeOf(p.Value).Size))) return false;
        bool changed = false;
        foreach (var owner in plan)
        {
            if (_frameTypes.TryGetValue(owner.Start, out TypeSig? existing) && existing.Key == owner.Type.Key) continue;
            if (!PromoteCompatibleFrameOwner(owner.Start, owner.Size, owner.Type, refine: true)) return false;
            changed = true;
        }
        // Values already built before refinement have their old representation.
        // Do not read a newly invented uninitialized whole local in this build.
        if (changed) return false;
        bool WholeView(int at, TypeSig type)
        {
            var extent = _p.Layouts.SizeOf(type);
            if (!extent.Known || extent.Size <= 0) return false;
            if (at >= end || (long)at + extent.Size <= first) return true;
            return plan.Any(p => p.Start == at && p.Size == extent.Size && p.Type.Key == type.Key);
        }
        if (_frameVars.Any(p => !WholeView(p.Key.Offset, p.Value.Type))) return false;
        foreach (var owner in plan)
            fields.Add(new HLocal(FrameVar(owner.Start, owner.Type)) { Type = owner.Type });
        return true;
    }
}
