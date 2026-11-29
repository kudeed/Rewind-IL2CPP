using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly record struct InitializedFrameField(int Offset, int Size, TypeSig Type, FieldSlot[] Path);

    // A whole typed copy can receive a stack value assembled as zero bytes plus complete fields.
    // Its first reference field may already have given the source slot the weak type object. Do not
    // reinterpret that object as the struct or retype its other lifetimes: reconstruct this one copy
    // from the actual most recent writes, keeping managed references as managed references.
    private bool TryEmitInitializedFrameCopy(Node to, Node from, PLocation target, int size, ulong address)
    {
        if (size is <= 0 or > 4096 || target.Location is not HLocal || !IsStructType(target.Type) ||
            !ClosedBlockType(target.Type) || !Nameable(target.Type) ||
            _p.Layouts.SizeOf(target.Type) is not { Known: true } layout || layout.Size != size ||
            StackOffsetOf(from, 0) is not int start || start >= 0 || (long)start + size > 0 ||
            StackOffsetOf(to, 0) is not int targetAt || targetAt >= 0 || (long)targetAt + size > 0 ||
            (start < (long)targetAt + size && targetAt < (long)start + size) ||
            _node is not { Op: Op.Call, Block: { } block } call ||
            BlockCopies.Of(call, _p.Helpers) is not { IsCopy: true } copy || copy.Bytes != size ||
            !ReferenceEquals(copy.Destination, to) || !ReferenceEquals(copy.Operand, from)) return false;

        var fields = new List<InitializedFrameField>();
        bool Fields(TypeSig type, int offset, List<FieldSlot> path, int depth)
        {
            if (depth > 16 || fields.Count > 512 || !ClosedBlockType(type) || !Nameable(type) ||
                _p.Layouts.SizeOf(type) is not { Known: true, Size: > 0 } extent) return false;
            if (!IsStructType(type))
            {
                if (extent.Size is not (1 or 2 or 4 or 8) ||
                    !(IsReference(type) || type is PrimitiveSig or PointerSig || type.Definition is { IsEnum: true })) return false;
                fields.Add(new(offset, extent.Size, type, path.ToArray()));
                return true;
            }
            if (!BlockFields(type, out FieldSlot[] children)) return false;
            foreach (FieldSlot child in children)
            {
                if ((long)offset + child.Offset is < 0 or > int.MaxValue) return false;
                path.Add(child);
                if (!Fields(child.Type, offset + child.Offset, path, depth + 1)) return false;
                path.RemoveAt(path.Count - 1);
            }
            return true;
        }
        if (!Fields(target.Type, 0, [], 0) || fields.Count == 0) return false;

        // Follow only a unique predecessor chain. Every byte must have a concrete reaching store;
        // a call or unknown-address write can invalidate it, and a merge/loop needs a different proof.
        var writes = new Node?[size];
        int missing = size, budget = 8192;
        var visited = new HashSet<Block>();
        int before = block.Nodes.IndexOf(call);
        if (before < 0) return false;
        while (missing != 0)
        {
            if (!visited.Add(block) || visited.Count > 64 || !_cfg.IsReachable(block)) return false;
            for (int at = before - 1; at >= 0 && missing != 0; at--)
            {
                Node operation = block.Nodes[at];
                if (operation.Dead) continue;
                if (--budget < 0) return false;
                if (operation.Op == Op.Store && operation.In.Length == 2)
                {
                    if (StackOffsetOf(operation.In[0], 0) is not int written) return false;
                    int width = operation.In[1].Type.Bytes();
                    if (width is not (1 or 2 or 4 or 8)) return false;
                    long firstByte = Math.Max((long)start, written);
                    long lastByte = Math.Min((long)start + size, (long)written + width);
                    if (firstByte >= lastByte) continue;
                    int first = (int)(firstByte - start), end = (int)(lastByte - start);
                    for (int b = first; b < end; b++)
                        if (writes[b] == null) { writes[b] = operation; missing--; }
                }
                else if (operation.Op is Op.Jump or Op.Branch or Op.Switch) continue;
                else if (operation.Op is Op.Call or Op.TailCall || operation.IsEffect && operation.Op != Op.Load)
                    return false;
            }
            if (missing == 0) break;
            if (block.Preds.Count != 1) return false;
            block = block.Preds[0];
            before = block.Nodes.Count;
        }

        var occupied = new bool[size];
        var values = new List<(InitializedFrameField Field, HExpr Value)>();
        foreach (InitializedFrameField field in fields)
        {
            if (field.Offset < 0 || (long)field.Offset + field.Size > size) return false;
            for (int b = field.Offset; b < field.Offset + field.Size; b++)
            {
                if (occupied[b]) return false;
                occupied[b] = true;
            }
            if (Enumerable.Range(field.Offset, field.Size).All(b => writes[b]!.In[1].IsConstValue(0))) continue;
            Node store = writes[field.Offset]!;
            if (store.Addr == 0 || store.Block == null ||
                !Enumerable.Range(field.Offset, field.Size).All(b => ReferenceEquals(writes[b], store)) ||
                StackOffsetOf(store.In[0], 0) != start + field.Offset || store.In[1].Type.Bytes() != field.Size)
                return false;
            // A managed bool assignment may normalize a noncanonical native byte. Only a known
            // canonical one is reconstructed; zero was handled above without reading a bool value.
            if (field.Type.Key == _bool.Key && !store.In[1].IsConstValue(1)) return false;
            TypeSig? actual = Eval(store.In[1]) switch { SVal v => v.Type, SNewObject n => n.Type, _ => null };
            if (actual == null || (IsReference(field.Type)
                    ? !IsReference(actual) || !IsAssignable(actual, field.Type)
                    : field.Type is PointerSig ? actual is not PointerSig
                    : IsReference(actual) || actual is ByRefSig or PointerSig || IsStructType(actual))) return false;
            if (WrittenFrameField(store, start + field.Offset, field) is not { } value) return false;
            values.Add((field, value));
        }
        // The native initializer also initialized padding. No nonzero padding or unproved partial
        // reference may disappear into a sequence of managed field assignments.
        for (int b = 0; b < size; b++)
            if (!occupied[b] && !writes[b]!.In[1].IsConstValue(0)) return false;

        var captured = new List<(InitializedFrameField Field, HExpr Value)>();
        foreach (var (field, value) in values)
        {
            HVar saved = _h.NewLocal(field.Type, "s");
            var local = new HLocal(saved) { Type = field.Type };
            Emit(new HAssign(local, value), address);
            captured.Add((field, local));
        }
        HVar aggregate = _h.NewLocal(target.Type, "s");
        var result = new HLocal(aggregate) { Type = target.Type };
        Emit(new HAssign(result, DefaultOf(target.Type)), address);
        foreach (var (field, value) in captured)
        {
            HExpr member = result;
            foreach (FieldSlot slot in field.Path)
                member = new HField { Object = member, Field = slot.Field, DeclaringType = member.Type, Type = slot.Type };
            Emit(new HAssign(member, value), address);
        }
        Emit(new HAssign(target.Location, result), address);
        return true;
    }

    // Read the storage the original store actually wrote, not the store's source expression. That
    // expression might be a mutable field, or a phi that has changed since it was stored. Requiring
    // an emitted assignment also prevents a previously unresolved store from becoming a false zero.
    private HExpr? WrittenFrameField(Node store, int at, InitializedFrameField field)
    {
        if (store.Block == null || !_hblock.TryGetValue(store.Block, out HBlock? block)) return null;
        int? Offset(HExpr expression, int depth)
        {
            if (depth > 16) return null;
            if (expression is HLocal local)
                foreach (var (key, variable) in _frameVars)
                    if (ReferenceEquals(variable, local.Variable)) return key.Offset;
            if (expression is HField { Object: { } owner } member && IsStructType(owner.Type) &&
                _p.Layouts.Of(owner.Type!) is { Known: true } layout && Offset(owner, depth + 1) is int start)
            {
                FieldSlot[] matches = layout.Fields.Where(slot => ReferenceEquals(slot.Field, member.Field)).ToArray();
                if (matches.Length == 1 && member.Type?.Key == matches[0].Type.Key &&
                    (long)start + matches[0].Offset is >= int.MinValue and <= int.MaxValue)
                    return start + matches[0].Offset;
            }
            return null;
        }
        HExpr? found = null;
        foreach (HAssign assignment in block.Statements.OfType<HAssign>())
        {
            HExpr location = assignment.Target;
            if (assignment.Address != store.Addr || Offset(location, 0) is not int start ||
                location.Type is not { } held || _p.Layouts.SizeOf(held) is not { Known: true, Size: > 0 and <= 8 } width ||
                start > at || (long)at + field.Size > (long)start + width.Size) continue;
            HExpr value;
            if (IsReference(field.Type))
            {
                if (start != at || width.Size != field.Size || !IsReference(held)) continue;
                value = IsAssignable(held, field.Type) ? Coerce(location, field.Type)
                    : new HTypeExpr(HTypeOp.CastClass, field.Type, location) { Type = field.Type };
            }
            else
            {
                if (IsReference(held) || held is ByRefSig || IsStructType(held)) continue;
                HExpr bits = ExtractPart(BitsOfValue(location, width.Size), at - start, field.Size, _long);
                value = field.Type is PointerSig
                    ? new HConv(HConvKind.U, bits) { Type = field.Type }
                    : ValueFromBits(bits, field.Type, field.Size);
            }
            if (found != null) return null;
            found = value;
        }
        return found;
    }
}
