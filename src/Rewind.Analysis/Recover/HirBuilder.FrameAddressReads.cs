using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<Node, TypeSig> _readAddressPhis = [];

    // A load-only phi of already typed storage is an address, even when no
    // subsequent call supplies a byref parameter from which to infer its type.
    // Keep the addresses on the edges and the load at its original instruction.
    private TypeSig? MergedReadAddressPointee(Node phi)
    {
        if (_m.Image.Arch != CpuArch.Arm64 || _ptr != 8 ||
            phi is not { Op: Op.Phi, Type: VT.I64, Dead: false, Block: { } block } ||
            !block.Phis.Contains(phi) || !_cfg.IsReachable(block) ||
            block.Preds.Count is < 2 or > 8 || phi.In.Length != block.Preds.Count ||
            block.Preds.Distinct().Count() != block.Preds.Count ||
            block.Preds.Any(p => p.Scope != block.Scope || ReferenceEquals(p, block)) ||
            !_uses.TryGetValue(phi, out List<Node>? allUses))
            return null;
        Node[] reads = allUses.Where(n => !n.Dead).Distinct().ToArray();
        if (reads.Length == 0 || reads.Any(n =>
                n is not { Op: Op.Load, Aux: null, Addr: > 0, In.Length: 1, Block: { } use } ||
                !use.Nodes.Contains(n) ||
                !ReferenceEquals(n.In[0], phi) || use.Scope != block.Scope ||
                !_cfg.IsReachable(use) || !_cfg.Dominates(block, use) ||
                n.Type.Bytes() is not (1 or 2 or 4 or 8)))
            return null;
        int bytes = reads[0].Type.Bytes();
        if (reads.Any(n => n.Type.Bytes() != bytes)) return null;
        TypeSig? type = null;
        bool frame = false;
        for (int i = 0; i < phi.In.Length; i++)
        {
            Node input = phi.In[i]; Block predecessor = block.Preds[i];
            if (input.Dead || input.Type != VT.I64 || input.Op == Op.Phi ||
                !AddressAvailableOnEdge(input, predecessor) ||
                ReadMergeLocation(input, bytes, predecessor.Terminator!) is not { } place)
                return null;
            frame |= IsFrameAddress(input, out _);
            if (type != null && type.Key != place.Type.Key) return null;
            type = place.Type;
        }
        if (!frame || type == null) return null;
        _readAddressPhis[phi] = type;
        return type;
    }

    private HAssign? ReadAddressPhiCopy(Node phi, Node input, HVar variable)
    {
        if (_node is not { } consumer || !_readAddressPhis.TryGetValue(phi, out TypeSig? expected) ||
            variable.Type is not ByRefSig pointer || pointer.ElementType.Key != expected.Key ||
            _p.Layouts.SizeOf(expected) is not { Known: true, Size: > 0 } size ||
            ReadMergeLocation(input, size.Size, consumer) is not { } place || place.Type.Key != expected.Key)
            return null;
        return new HAssign(new HLocal(variable) { Type = variable.Type },
            new HAddressOf(place.Location) { Type = variable.Type });
    }

    private bool AddressAvailableOnEdge(Node input, Block predecessor) =>
        predecessor.Terminator is { } terminator && ReadNodeBefore(input, terminator);

    private bool ReadNodeBefore(Node node, Node consumer)
    {
        if (node.Dead || consumer.Dead || consumer.Block is not { } target ||
            !_fn.Blocks.Contains(target) || !_cfg.IsReachable(target) || !target.Nodes.Contains(consumer))
            return false;
        // IrBuilder.Const deliberately has no block. A pure literal has no
        // execution point to move; its metadata role is still proved separately.
        if (node is { Op: Op.Const, Aux: null, In.Length: 0, Block: null }) return true;
        if (node is { Op: Op.Param, Aux: null, In.Length: 0, Block: null })
            return _fn.Params.TryGetValue((int)node.Imm, out Node? parameter) && ReferenceEquals(parameter, node);
        if (node.Block is not { } source || source.Scope != target.Scope ||
            !_fn.Blocks.Contains(source) || !_cfg.IsReachable(source) || !source.Nodes.Contains(node))
            return false;
        return ReferenceEquals(source, target)
            ? source.Nodes.IndexOf(node) < target.Nodes.IndexOf(consumer)
            : _cfg.Dominates(source, target);
    }

    // Only exact, whole scalar/reference locations. No arithmetic pointers,
    // partial scalar reads, overlapping fields or guessed untyped frame cells.
    private PLocation? ReadMergeLocation(Node address, int bytes, Node consumer)
    {
        if (address.Dead || address.Type != VT.I64 || bytes is not (1 or 2 or 4 or 8) ||
            !ReadNodeBefore(address, consumer)) return null;
        PLocation? place = null;
        if (IsFrameAddress(address, out int at))
        {
            var owners = _frameTypes.Where(p =>
                _p.Layouts.SizeOf(p.Value) is { Known: true, Size: > 0 } extent &&
                at < p.Key + (long)extent.Size && p.Key < at + (long)bytes).ToArray();
            if (owners.Length != 1 || FrameConflicts.Contains(owners[0].Key) ||
                owners[0].Value.ContainsGenericParameter ||
                !ExactReadInterval(owners[0].Value, at - owners[0].Key, bytes))
                return null;
            place = FramePlace(at, bytes) as PLocation;
        }
        else if (CaptureMetadataStaticPath(address) is { Steps.Length: 1 } path &&
            path.Steps[0].Role == "Il2CppClass.static_fields" &&
            path.Owner is TypeDefSig { Definition.IsGenericDefinition: false } &&
            !path.Owner.ContainsGenericParameter &&
            // Normalization can make TypeInfo a detached symbolic leaf.
            // CaptureMetadataStaticPath has already proved its exact metadata role.
            (path.Root is { Op: Op.SlotValue, Type: VT.I64, Dead: false,
                Aux: null, In.Length: 0, Block: null } || ReadNodeBefore(path.Root, path.Steps[0].Load)) &&
            (ReferenceEquals(address, path.Steps[0].Load) || ReadNodeBefore(path.Steps[0].Load, address)))
        {
            FieldSlot[] touched = _p.Layouts.Statics(path.Owner).Where(f =>
                f.Offset < (long)path.FieldOffset + bytes && path.FieldOffset < (long)f.Offset + f.Size).ToArray();
            if (touched.Length != 1) return null;
            FieldSlot slot = touched[0];
            if (!slot.Field.IsStatic || slot.Field.IsLiteral || slot.Field.IsThreadStatic ||
                slot.Field.Offset != slot.Offset || slot.Type.Key != slot.Field.Type.Key ||
                !ReferenceEquals(slot.Field.DeclaringType, path.Owner.Definition) ||
                path.FieldOffset < slot.Offset || (long)path.FieldOffset + bytes > (long)slot.Offset + slot.Size)
                return null;
            var field = new HField { Object = null, Field = slot.Field, DeclaringType = path.Owner, Type = slot.Type };
            int inside = path.FieldOffset - slot.Offset;
            if (!ExactReadInterval(slot.Type, inside, bytes)) return null;
            if (inside == 0 && _p.Layouts.SizeOf(slot.Type) is { Known: true } size && size.Size == bytes)
                place = new PLocation(field, slot.Type);
            else if (IsStructType(slot.Type) && !slot.Type.ContainsGenericParameter)
                place = FieldPlace(field, slot.Type, inside, bytes) as PLocation;
        }
        if (place == null || place.Type.ContainsGenericParameter || Open(place.Type) ||
            place.Type is PointerSig or ByRefSig || IsStructType(place.Type) ||
            _p.Layouts.SizeOf(place.Type) is not { Known: true } known || known.Size != bytes ||
            !(IsNumber(place.Type) || IsBoolType(place.Type) || IsReference(place.Type)))
            return null;
        return place;
    }

    private bool ExactReadInterval(TypeSig type, int offset, int bytes, int depth = 0)
    {
        if (depth >= 12 || type.ContainsGenericParameter || Open(type) ||
            type is PointerSig or ByRefSig || offset < 0 ||
            _p.Layouts.SizeOf(type) is not { Known: true, Size: > 0 } whole ||
            offset + (long)bytes > whole.Size)
            return false;
        if (!IsStructType(type))
            return offset == 0 && whole.Size == bytes &&
                (IsNumber(type) || IsBoolType(type) || IsReference(type));
        var layout = _p.Layouts.Of(type);
        if (!layout.Known) return false;
        FieldSlot[] touched = layout.Fields.Where(f =>
            f.Offset < (long)offset + bytes && offset < (long)f.Offset + f.Size).ToArray();
        if (touched.Length != 1) return false;
        FieldSlot field = touched[0];
        TypeSig[] arguments = type is GenericInstSig generic ? generic.Arguments : [];
        return !field.Field.IsStatic && ReferenceEquals(field.Field.DeclaringType, type.Definition) &&
            field.Offset <= offset && field.Size > 0 &&
            (long)offset + bytes <= (long)field.Offset + field.Size &&
            _m.Sigs.Substitute(field.Field.Type, arguments, []).Key == field.Type.Key &&
            _p.Layouts.SizeOf(field.Type) is { Known: true } size && size.Size == field.Size &&
            ExactReadInterval(field.Type, offset - field.Offset, bytes, depth + 1);
    }

    // CSEL may choose between an out-local and a string-literal usage cell, or
    // between two typed fields. Only the selected value is read, at the original
    // load; neither address is interpreted as a managed integer.
    private Sem? SelectedFrameRead(Node read)
    {
        if (_m.Image.Arch != CpuArch.Arm64 || _ptr != 8 ||
            read is not { Op: Op.Load, Dead: false, Aux: null, Addr: > 0, In.Length: 1, Block: { } block } ||
            read.Type.Bytes() is not (1 or 2 or 4 or 8) ||
            read.In[0] is not { Op: Op.Select, Type: VT.I64, Dead: false, Aux: null, Addr: > 0, In.Length: 3 } choice ||
            !ReferenceEquals(choice.Block, block) || choice.In.Any(n => n.Dead) ||
            choice.In[0].Type != VT.I1 || !ReadNodeBefore(choice.In[0], choice) ||
            choice.In[1].Type != VT.I64 || choice.In[2].Type != VT.I64 ||
            _materialize.Contains(choice) || !_uses.TryGetValue(choice, out List<Node>? uses) ||
            uses.Any(n => !n.Dead && !ReferenceEquals(n, read)) ||
            !IsFrameAddress(choice.In[1], out _) && !IsFrameAddress(choice.In[2], out _))
            return null;
        int selected = block.Nodes.IndexOf(choice), loaded = block.Nodes.IndexOf(read);
        if (selected < 0 || loaded <= selected) return null;
        for (int i = selected + 1; i < loaded; i++)
            if (!block.Nodes[i].Dead && block.Nodes[i].IsEffect) return null;
        int bytes = read.Type.Bytes();
        HExpr? Operand(Node address)
        {
            if (ReadMergeLocation(address, bytes, choice) is { } place) return place.Location;
            if (bytes == 8 && address.IsConst && address.UImm != 0 && ReadNodeBefore(address, choice) &&
                _m.ResolveUsageSlot(address.UImm) is { Kind: UsageKind.StringLiteral, String: { } literal })
                return new HConst(literal, _string);
            return null;
        }
        HExpr? first = Operand(choice.In[1]), second = Operand(choice.In[2]);
        if (first?.Type == null || second?.Type == null || first.Type.Key != second.Type.Key) return null;
        return new SVal(new HSelect(Condition(choice.In[0]), first, second) { Type = first.Type });
    }
}
