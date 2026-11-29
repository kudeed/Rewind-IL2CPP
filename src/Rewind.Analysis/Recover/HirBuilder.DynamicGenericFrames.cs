using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // An immutable stack address is safe to park even before its independent managed type is known.
    private readonly HashSet<Node> _genericFrameAddresses = [];

    /// <summary>
    /// A fully shared generic local is allocated below the fixed frame by subtracting align16(sizeof(T)).
    /// Its address is not a constant frame offset. Give it storage only when a typed use independently
    /// identifies the same T; capacity alone must not turn arbitrary stack bytes into a managed value.
    /// </summary>
    private void PlanDynamicGenericFrames()
    {
        if (_ptr != 8 || _m.Image.Arch != CpuArch.Arm64 || _m.Image.Format != ImageFormat.Elf ||
            !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? entry)) return;
        Node[] nodes = _fn.Blocks.SelectMany(b => b.Nodes).Where(n => !n.Dead).ToArray();
        var fixedOffsets = new Dictionary<Node, long?>();
        long? Fixed(Node n, int depth = 0)
        {
            if (depth > 64 || n.Dead || n.Type != VT.I64) return null;
            if (ReferenceEquals(n, entry)) return 0;
            if (fixedOffsets.TryGetValue(n, out long? cached)) return cached;
            long? result = null;
            try
            {
                if (n.In.Length == 2 && n.Op is Op.Add or Op.Sub && n.In[1].IsConst && Fixed(n.In[0], depth + 1) is long left)
                    result = n.Op == Op.Add ? checked(left + IrBuilder.SImm(n.In[1])) : checked(left - IrBuilder.SImm(n.In[1]));
                else if (n.In.Length == 2 && n.Op == Op.Add && n.In[0].IsConst && Fixed(n.In[1], depth + 1) is long right)
                    result = checked(right + IrBuilder.SImm(n.In[0]));
            }
            catch (OverflowException) { }
            fixedOffsets[n] = result;
            return result;
        }
        long bottom = 0;
        foreach (Node n in nodes)
            if (Fixed(n) is long offset) bottom = Math.Min(bottom, offset);
        foreach (FrameObject frame in _l.Frame) bottom = Math.Min(bottom, frame.Offset);

        var shapes = new Dictionary<Node, TypeSig?>();
        TypeSig? Shape(Node address, int depth = 0)
        {
            if (depth > 64 || address.Dead || address.Op != Op.Sub || address.Type != VT.I64 || address.In.Length != 2) return null;
            if (shapes.TryGetValue(address, out TypeSig? cached)) return cached;
            shapes[address] = null; // a malformed cyclic value is not an allocation chain
            if (AlignedRuntimeSize(address.In[1]) is not { } type) return null;
            Node parent = address.In[0];
            long? fixedParent = Fixed(parent);
            if (fixedParent is long root)
            {
                if (root != bottom || root > 0 || (root & 15) != 0) return null;
            }
            else if (Shape(parent, depth + 1) == null) return null;
            // Two distinct children of the same address may overlap or reuse one lifetime. The existing
            // fixed-frame lifetime splitter does not prove that case, so do not create independent locals.
            foreach (Node other in nodes)
            {
                if (ReferenceEquals(other, address) || other.Op != Op.Sub || other.Type != VT.I64 || other.In.Length != 2 || other.In[1].IsConst)
                    continue;
                bool sameParent = ReferenceEquals(other.In[0], parent) ||
                    fixedParent is long at && Fixed(other.In[0]) == at;
                if (sameParent) return null;
            }
            shapes[address] = type;
            return type;
        }
        foreach (Node n in nodes) if (n.Op == Op.Sub) Shape(n);
        var candidates = shapes.Where(pair => pair.Value != null).ToDictionary(pair => pair.Key, pair => pair.Value!);
        if (candidates.Count == 0) return;
        _genericFrameAddresses.UnionWith(candidates.Keys);
        // Reuse the normal spill proof before looking for typed uses. It checks every reaching write,
        // partial overlap, call that can reach the slot, and exceptional predecessor. This associates
        // parked loads with an immutable address; it does not assign that address a managed type.
        var parked = new HashSet<int>();
        foreach (Node n in nodes)
            if (n.Op == Op.Store && n.In.Length == 2 && _genericFrameAddresses.Contains(n.In[1]) &&
                StackOffsetOf(n.In[0], 0) is int at)
                parked.Add(at);
        foreach (int slot in parked) PlanSlot(slot);

        var anchored = new HashSet<Node>();
        var copies = new List<(Node To, Node From)>();
        foreach (Node n in nodes)
        {
            if (n.Op is not (Op.Call or Op.TailCall)) continue;
            if (BlockCopies.Of(n, _p.Helpers, tail: true) is { IsCopy: true } copy && RuntimeSizeOf(copy.Size) is { } copied)
            {
                Node destination = UnparkedMemoryAddress(copy.Destination), operand = UnparkedMemoryAddress(copy.Operand);
                bool to = candidates.TryGetValue(destination, out TypeSig? target) && target.Key == copied.Key;
                bool from = candidates.TryGetValue(operand, out TypeSig? source) && source.Key == copied.Key;
                if (to && from) copies.Add((destination, operand));
                else if (to && ProvenMemoryType(operand)?.Key == copied.Key) anchored.Add(destination);
                else if (from && ProvenMemoryType(destination)?.Key == copied.Key) anchored.Add(operand);
            }
            if (n.Aux is not CallInfo { Indirect: false, Intrinsic: null } call ||
                _p.Helpers.At(call.Target) is not { } helper ||
                helper.Kind is not (HelperKind.GetInstanceFieldDataPointer or HelperKind.WriteInstanceFieldData) ||
                IntAt(n, 1) is not { } descriptor || GenericMemoryFieldInfo(descriptor) is not { } field)
                continue;
            TypeSig owner = field.DeclaringType ?? field.Field.DeclaringType.Sig;
            Node? receiver = IntAt(n, 0) is { } given ? UnparkedMemoryAddress(given) : null;
            if (receiver != null && owner.IsValueType && candidates.TryGetValue(receiver, out TypeSig? held) && owner.Key == held.Key)
                anchored.Add(receiver);
            // The non-template writer's source is a buffer, not the scalar value of the template overload.
            if (helper.Name == "_Z40il2cpp_codegen_write_instance_field_dataPvP9FieldInfoS_j" && helper.IntArgs == 4 &&
                IntAt(n, 2) is { } rawData && UnparkedMemoryAddress(rawData) is { } data &&
                candidates.TryGetValue(data, out TypeSig? payload) &&
                IntAt(n, 3) is { } width && RuntimeFieldType(field).Key == payload.Key && SizeMatchesWholeType(width, payload))
                anchored.Add(data);
        }
        for (bool changed = true; changed;)
        {
            changed = false;
            foreach (var (to, from) in copies)
            {
                if (anchored.Contains(to)) changed |= anchored.Add(from);
                if (anchored.Contains(from)) changed |= anchored.Add(to);
            }
        }
        foreach (Node address in anchored)
        {
            TypeSig type = candidates[address];
            // A fixed-width raw access cannot mean a whole T whose value layout is runtime-dependent.
            // Whole-size block operations and metadata field accesses do not take this unsafe shortcut.
            if (type.ContainsGenericParameter && (type is GenericParamSig || type.IsValueType) &&
                nodes.Any(n => n.Op is Op.Load or Op.Store && n.In.Length > 0 &&
                    MetadataAddress(n.In[0], out Node? basis, out _) && ReferenceEquals(UnparkedMemoryAddress(basis!), address)))
                continue;
            HVar variable = _h.NewLocal(type, "generic");
            variable.AddressTaken = true;
            _sem[address] = new SRef(new HLocal(variable) { Type = type }, type);
        }
        // PlanAddressSpills runs afterwards. Its existing reaching-definition and call-alias checks then
        // preserve any of these addresses parked in fixed stack slots, exactly as for an incoming ref T.
    }

    /// <summary>Exact 64-bit round-up of the proved uint32 sizeof value, without 32-bit overflow.</summary>
    private TypeSig? AlignedRuntimeSize(Node aligned)
    {
        if (aligned.Type != VT.I64 || aligned.Op != Op.And || aligned.In.Length != 2) return null;
        Node sum = aligned.In[0], mask = aligned.In[1];
        if (!mask.IsConst && sum.IsConst) (sum, mask) = (mask, sum);
        if (!mask.IsConst || mask.Type != VT.I64 || mask.UImm is not (0x1FFFFFFF0UL or 0xFFFFFFFFFFFFFFF0UL) ||
            sum.Op != Op.Add || sum.Type != VT.I64 || sum.In.Length != 2) return null;
        Node size = sum.In[0], padding = sum.In[1];
        if (!padding.IsConst && size.IsConst) (size, padding) = (padding, size);
        if (!padding.IsConstValue(15) || padding.Type != VT.I64) return null;
        return RuntimeSizeOf(size);
    }

    private Node UnparkedMemoryAddress(Node address)
    {
        var seen = new HashSet<Node>();
        while (seen.Add(address) && _refLoads.TryGetValue(address, out Node? source)) address = source;
        return address;
    }

    /// <summary>Metadata names a buffer's storage type without evaluating a call or reading program data.</summary>
    private TypeSig? ProvenMemoryType(Node address)
    {
        address = UnparkedMemoryAddress(address);
        if (RuntimeStaticFieldProjection(address) is { Type: { } staticType }) return staticType;
        if (_sem.TryGetValue(address, out Sem? bound))
        {
            if (bound is SArrayAddress array && DeferredArrayPlace(array, -1) is PLocation element) return element.Type;
            if (bound is SRef reference) return reference.Type;
            if (bound is SVal { Type: ByRefSig byRef }) return byRef.ElementType;
            if (bound is SVal { Type: PointerSig pointer }) return pointer.ElementType;
        }
        if (address.Op == Op.Proj && address.Imm == 0 && address.In.Length == 1 &&
            address.In[0] is { Op: Op.Call, Aux: CallInfo { Indirect: false, Intrinsic: null } call } operation &&
            _p.Helpers.KindAt(call.Target) == HelperKind.GetInstanceFieldDataPointer &&
            IntAt(operation, 1) is { } descriptor && GenericMemoryFieldInfo(descriptor) is { } field)
            return RuntimeFieldType(field);
        return null;
    }

    private TypeSig RuntimeFieldType(SFieldInfo field) => field.DeclaringType is GenericInstSig owner
        ? _m.Sigs.Substitute(field.Field.Type, owner.Arguments, []) : field.Field.Type;

    /// <summary>Only an exact FieldInfo metadata slot or entry in the known class's immutable fields table.</summary>
    private SFieldInfo? GenericMemoryFieldInfo(Node address)
    {
        if (MergedMetadata(address) is SFieldInfo direct) return direct;
        if (!MetadataAddress(address, out Node? basis, out long offset)) return null;
        if (MergedMetadata(basis!) is SFieldInfo first)
        {
            TypeSig owner = first.DeclaringType ?? first.Field.DeclaringType.Sig;
            if (owner.Definition is not { } definition) return null;
            int index = Array.IndexOf(definition.Fields, first.Field);
            if (index < 0) return null;
            try { return RuntimeFieldInfo(owner, checked((long)index * _p.Klass.FieldInfoSize + offset)); }
            catch (OverflowException) { return null; }
        }
        if (basis is not { Op: Op.Load } load || !OrdinaryMetadataPointerLoad(load) ||
            !MetadataAddress(load.In[0], out Node? klass, out long member) || member != _p.Klass.Fields ||
            MergedMetadata(klass!) is not SKlass type)
            return null;
        return RuntimeFieldInfo(type.Type, offset);
    }
}
