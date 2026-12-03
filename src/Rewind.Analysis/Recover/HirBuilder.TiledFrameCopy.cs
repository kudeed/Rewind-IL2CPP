using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private bool TiledCopyExactValue(TypeSig type, int depth = 0)
    {
        if (depth > 16 || !TiledZeroExactRepresentation(type)) return false;
        if (type is PrimitiveSig primitive) return primitive.Element is
            Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
            Il2CppTypeEnum.I or Il2CppTypeEnum.U or Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8;
        if (type is PointerSig || type.Definition is { IsEnum: true }) return true;
        return IsStructType(type) && _p.Layouts.Of(type).Fields.All(f => TiledCopyExactValue(f.Type, depth + 1));
    }

    // Keep the original buffer-read snapshot; never infer an element type from
    // a byte count or evaluate an unknown pointer while deciding this proof.
    private bool TiledCopySource(Node address, int size, out List<HExpr> fields)
    {
        fields = [];
        Node current = address;
        long offset = 0;
        var seen = new HashSet<Node>();
        while (seen.Add(current) && seen.Count <= 32)
        {
            if (current.Type == VT.I64 && _sem.TryGetValue(current, out Sem? semantic) &&
                semantic is SVal { Expr: HLocal { Type: PointerSig { ElementType.IsVoid: true } } pointer } value &&
                NativeArrayBufferElement(pointer) is { } element)
            {
                if (_p.Layouts.SizeOf(element) is not { Known: true, Size: > 0 } extent ||
                    offset < 0 || offset > extent.Size - (long)size) return false;
                var parts = new AddressParts(current, value, offset, null, 0);
                if (RunOf(NativeStructPointerPlace(parts, pointer, element, size)) is not { } run ||
                    run.Type.Key != element.Key || run.Offset != offset ||
                    !FieldsIn(run.Owner, run.Type, run.Offset, size, fields) || fields.Count > 256) return false;
                long bytes = 0;
                foreach (HExpr field in fields)
                {
                    if (field.Type is not { } type || !TiledCopyExactValue(type) ||
                        _p.Layouts.SizeOf(type) is not { Known: true, Size: > 0 } fieldSize) return false;
                    bytes += fieldSize.Size;
                }
                // FieldsIn rejects overlap/cut scalars. Exact total extent now
                // proves no unrepresented gap, including padding, was skipped.
                return bytes == size;
            }
            if (current.Type != VT.I64 || current.In.Length != 2) return false;
            Node baseNode, constant;
            long sign;
            if (current.Op == Op.Add && current.In[1].IsConst)
            { baseNode = current.In[0]; constant = current.In[1]; sign = 1; }
            else if (current.Op == Op.Add && current.In[0].IsConst)
            { baseNode = current.In[1]; constant = current.In[0]; sign = 1; }
            else if (current.Op == Op.Sub && current.In[1].IsConst)
            { baseNode = current.In[0]; constant = current.In[1]; sign = -1; }
            else return false;
            long delta = IrBuilder.SImm(constant);
            if (delta is < -1048576 or > 1048576) return false;
            offset += sign * delta;
            current = baseNode;
        }
        return false;
    }

    private bool TryEmitTiledFrameCopy(Node destination, Node source, int size, ulong address)
    {
        if (_ptr != 8 || size is <= 0 or > 1048576 || !IsFrameAddress(destination, out int start)) return false;
        long end = (long)start + size, next = start;
        var plan = new List<(int Start, TypeSig Type, int Size)>();
        foreach (var (at, type) in _frameTypes.OrderBy(p => p.Key))
        {
            var extent = _p.Layouts.SizeOf(type);
            if (!extent.Known || extent.Size <= 0) return false;
            if (at >= end || (long)at + extent.Size <= start) continue;
            if (at != next || (long)at + extent.Size > end || !TiledCopyExactValue(type)) return false;
            plan.Add((at, type, extent.Size)); next += extent.Size;
            if (plan.Count > 256) return false;
        }
        if (plan.Count < 2 || next != end) return false;
        bool ExactView(int at, TypeSig type)
        {
            var extent = _p.Layouts.SizeOf(type);
            if (!extent.Known || extent.Size <= 0) return false;
            if (at >= end || (long)at + extent.Size <= start) return true;
            return plan.Any(p => p.Start == at && p.Size == extent.Size && p.Type.Key == type.Key);
        }
        List<HExpr> sources;
        if (RefinedFrameTypes.Any(p => !ExactView(p.Key, p.Value)) ||
            _frameVars.Any(p => !ExactView(p.Key.Offset, p.Value.Type)) ||
            _rawCells.Any(p => p.Value <= 0 || p.Key < end && start < (long)p.Key + p.Value) ||
            !(IsFrameAddress(source, out _)
                ? TiledFrameCopySource(source, start, size, plan, out sources)
                : TiledCopySource(source, size, out sources)) || sources.Count != plan.Count) return false;
        for (int i = 0; i < plan.Count; i++)
            if (sources[i].Type?.Key != plan[i].Type.Key ||
                _p.Layouts.SizeOf(sources[i].Type!).Size != plan[i].Size) return false;
        // All proof checks precede locals/emission. Snapshot every source value
        // before the first destination write, even when the original buffer can
        // alias these stack views. Preserve each original field's bit pattern.
        var snapshots = new HVar[plan.Count];
        for (int i = 0; i < plan.Count; i++)
        {
            snapshots[i] = _h.NewLocal(plan[i].Type, "copy");
            Emit(new HAssign(new HLocal(snapshots[i]) { Type = plan[i].Type }, sources[i]), address);
        }
        for (int i = 0; i < plan.Count; i++)
            Emit(new HAssign(new HLocal(FrameVar(plan[i].Start, plan[i].Type)) { Type = plan[i].Type },
                new HLocal(snapshots[i]) { Type = plan[i].Type }), address);
        return true;
    }
}
